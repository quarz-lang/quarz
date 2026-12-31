//! Array, Hash, Set, their builders, Range, Enumerator and the
//! comparison-based Enumerable extensions.

use crate::keys;
use crate::rc::Rc;
use std::cell::RefCell;

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn, OwnedNativeFn};
use crate::value::*;

use super::{block, collect, int, string};

/// In-place variants used when the caller owns the receiver
/// (`xs = xs.push(x)`): `Rc::make_mut` mutates without copying when the
/// reference is unique.
pub fn register_owned(m: &mut super::Registry<OwnedNativeFn>) {
    owned!(m, "Array#push", |_, r, a| {
        owned_update(r, |v| v.extend(a.pos.iter().cloned()))
    });
    owned!(m, "Array#pop", |_, r, _| {
        owned_update(r, |v| {
            v.pop();
        })
    });
    owned!(m, "Array#shift", |_, r, _| {
        owned_update(r, |v| {
            if !v.is_empty() {
                v.remove(0);
            }
        })
    });
    owned!(m, "Array#unshift", |_, r, a| {
        owned_update(r, |v| v.insert(0, a.arg(0).clone()))
    });
    owned!(m, "Array#concat", |i, r, a| {
        let other = match arr(i, a.arg(0)) {
            Ok(o) => o.clone(),
            Err(e) => return Err((e, r)),
        };
        owned_update(r, |v| v.extend(other.iter().cloned()))
    });
    owned!(m, "Array#+", |i, r, a| {
        let other = match arr(i, a.arg(0)) {
            Ok(o) => o.clone(),
            Err(e) => return Err((e, r)),
        };
        owned_update(r, |v| v.extend(other.iter().cloned()))
    });
    owned!(m, "Array#set", |i, r, a| {
        let idx = match int(i, a.arg(0), "index") {
            Ok(x) => x,
            Err(e) => return Err((e, r)),
        };
        let n = match &r {
            Value::Array(v) => v.len() as i64,
            _ => 0,
        };
        let idx = if idx < 0 { n + idx } else { idx };
        if idx < 0 || idx >= n {
            return Err((i.err_index("index out of bounds"), r));
        }
        let value = a.arg(1).clone();
        owned_update(r, |v| v[idx as usize] = value)
    });
    owned!(m, "Array#delete", |i, r, a| {
        let keep = match kept_by_equality(i, &r, a.arg(0)) {
            Ok(keep) => keep,
            Err(e) => return Err((e, r)),
        };
        let mut k = 0;
        owned_update(r, |v| {
            v.retain(|_| {
                k += 1;
                keep[k - 1]
            })
        })
    });
    owned!(m, "Array#compact", |_, r, _| {
        owned_update(r, |v| v.retain(|x| !x.is_nil()))
    });
    owned!(m, "Array#reverse", |_, r, _| owned_update(r, |v| v
        .reverse()));
    // A key whose own `==` or `hash` may run is updated by `map_put` and
    // the like, which leave the table as it was when they raise.
    owned!(m, "Hash#put", |_, r, a| {
        if keys::is_custom(a.arg(0)) {
            return owned_hash_try(r, |h| {
                map_put(h.values_mut(), a.arg(0).clone(), a.arg(1).clone()).map(|_| ())
            });
        }
        owned_hash_update(r, |h| {
            h.insert(a.arg(0).clone(), a.arg(1).clone());
        })
    });
    owned!(m, "Hash#delete", |_, r, a| {
        if keys::is_custom(a.arg(0)) {
            return owned_hash_try(r, |h| map_remove(h.values_mut(), a.arg(0)).map(|_| ()));
        }
        owned_hash_update(r, |h| {
            h.shift_remove(a.arg(0));
        })
    });
    owned!(m, "Set#add", |_, r, a| {
        if keys::is_custom(a.arg(0)) {
            return owned_set_try(r, |s| set_put(s, a.arg(0).clone()).map(|_| ()));
        }
        owned_set_update(r, |s| {
            s.insert(a.arg(0).clone());
        })
    });
    owned!(m, "Set#delete", |_, r, a| {
        if keys::is_custom(a.arg(0)) {
            return owned_set_try(r, |s| set_remove(s, a.arg(0)).map(|_| ()));
        }
        owned_set_update(r, |s| {
            s.shift_remove(a.arg(0));
        })
    });
}

fn owned_update(recv: Value, f: impl FnOnce(&mut Vec<Value>)) -> Result<Value, (Flow, Value)> {
    match recv {
        Value::Array(mut rc) => {
            crate::value::unique_mut(&mut rc).with_values(f);
            Ok(Value::Array(rc))
        }
        other => Err((Flow::Raise(Value::Nil), other)),
    }
}

fn owned_hash_update(recv: Value, f: impl FnOnce(&mut HashData)) -> Result<Value, (Flow, Value)> {
    match recv {
        Value::Hash(mut rc) => {
            f(crate::value::unique_mut(&mut rc));
            Ok(Value::Hash(rc))
        }
        other => Err((Flow::Raise(Value::Nil), other)),
    }
}

/// `owned_hash_update` with an update that may fail, having changed
/// nothing then.
fn owned_hash_try(
    recv: Value,
    f: impl FnOnce(&mut HashData) -> Result<(), Flow>,
) -> Result<Value, (Flow, Value)> {
    match recv {
        Value::Hash(mut rc) => match f(crate::value::unique_mut(&mut rc)) {
            Ok(()) => Ok(Value::Hash(rc)),
            Err(e) => Err((e, Value::Hash(rc))),
        },
        other => Err((Flow::Raise(Value::Nil), other)),
    }
}

/// `owned_set_update` with an update that may fail (see `owned_hash_try`).
fn owned_set_try(
    recv: Value,
    f: impl FnOnce(&mut ValueSet) -> Result<(), Flow>,
) -> Result<Value, (Flow, Value)> {
    match recv {
        Value::Set(mut rc) => match f(crate::value::unique_mut(&mut rc)) {
            Ok(()) => Ok(Value::Set(rc)),
            Err(e) => Err((e, Value::Set(rc))),
        },
        other => Err((Flow::Raise(Value::Nil), other)),
    }
}

fn owned_set_update(recv: Value, f: impl FnOnce(&mut ValueSet)) -> Result<Value, (Flow, Value)> {
    match recv {
        Value::Set(mut rc) => {
            f(crate::value::unique_mut(&mut rc));
            Ok(Value::Set(rc))
        }
        other => Err((Flow::Raise(Value::Nil), other)),
    }
}

pub fn register(m: &mut super::Registry<NativeFn>) {
    // Array
    native!(m, "Array.new", array_new);
    native!(m, "Array.build", array_build);
    native!(m, "Array#each", |i, r, a| {
        if a.block.is_none() {
            return super::numeric::enumerator(i, r, "Array#each", vec![]);
        }
        array_each(i, r, a)
    });
    native!(m, "Array#each_index", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for k in 0..arr_data(i, r)?.len() {
            rb.call(i, smallvec::SmallVec::from([Value::Int(k as i64)]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Array#reverse_each", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for x in arr_data(i, r)?.iter().rev() {
            rb.call(i, smallvec::SmallVec::from([x]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Array#at", |i, r, a| {
        Ok(index_data(arr_data(i, r)?, int(i, a.arg(0), "index")?))
    });
    native!(m, "Array#fetch", |i, r, a| {
        let idx = int(i, a.arg(0), "index")?;
        let items = arr_data(i, r)?;
        let n = items.len() as i64;
        let at = if idx < 0 { n + idx } else { idx };
        if at >= 0 && at < n {
            return Ok(items.get(at as usize).unwrap_or(Value::Nil));
        }
        match &a.block {
            Some(b) => i.call_block(b, smallvec::SmallVec::from([Value::Int(idx)])),
            None => Ok(a.arg(1).clone()),
        }
    });
    native!(m, "Array#first", array_first);
    native!(m, "Array#first?", |i, r, _| {
        Ok(arr_data(i, r)?.get(0).unwrap_or(Value::Nil))
    });
    native!(m, "Array#last", array_last);
    native!(m, "Array#last?", |i, r, _| {
        let items = arr_data(i, r)?;
        Ok(items
            .len()
            .checked_sub(1)
            .and_then(|k| items.get(k))
            .unwrap_or(Value::Nil))
    });
    native!(m, "Array#push", |i, r, a| {
        update(i, r, |v| v.extend(a.pos.iter().cloned()))
    });
    native!(m, "Array#pop", |i, r, _| {
        update(i, r, |v| {
            v.pop();
        })
    });
    native!(m, "Array#shift", |i, r, _| {
        update(i, r, |v| {
            if !v.is_empty() {
                v.remove(0);
            }
        })
    });
    native!(m, "Array#unshift", |i, r, a| {
        update(i, r, |v| v.insert(0, a.arg(0).clone()))
    });
    native!(m, "Array#insert", array_insert);
    native!(m, "Array#set", array_set);
    native!(m, "Array#delete", |i, r, a| {
        let keep = kept_by_equality(i, r, a.arg(0))?;
        let mut k = 0;
        update(i, r, |v| {
            v.retain(|_| {
                k += 1;
                keep[k - 1]
            })
        })
    });
    native!(m, "Array#delete_at", array_delete_at);
    native!(m, "Array#concat", |i, r, a| {
        let other = arr(i, a.arg(0))?;
        update(i, r, |v| v.extend(other.iter().cloned()))
    });
    native!(m, "Array#+", |i, r, a| {
        let other = arr(i, a.arg(0))?;
        update(i, r, |v| v.extend(other.iter().cloned()))
    });
    native!(m, "Array#-", |i, r, a| {
        let other = arr(i, a.arg(0))?;
        update(i, r, |v| v.retain(|x| !other.contains(x)))
    });
    native!(m, "Array#*", |i, r, a| {
        if a.arg(0).is_str() {
            return array_join(i, r, a);
        }
        let n = int(i, a.arg(0), "count")?.max(0) as usize;
        let items = arr(i, r)?;
        super::sized(i, &[items.len(), n, std::mem::size_of::<Value>()])?;
        Ok(Value::array(
            items
                .iter()
                .cloned()
                .cycle()
                .take(items.len() * n)
                .collect(),
        ))
    });
    native!(m, "Array#&", |i, r, a| {
        let other = arr(i, a.arg(0))?;
        let mut seen = ValueSet::default();
        for x in arr(i, r)?.iter() {
            if other.contains(x) {
                seen.insert(x.clone());
            }
        }
        Ok(Value::array(seen.into_iter().collect()))
    });
    native!(m, "Array#|", |i, r, a| {
        let mut seen: ValueSet = arr(i, r)?.iter().cloned().collect();
        seen.extend(arr(i, a.arg(0))?.iter().cloned());
        Ok(Value::array(seen.into_iter().collect()))
    });
    native!(m, "Array#reverse", |i, r, _| update(i, r, |v| v.reverse()));
    native!(m, "Array#rotate", array_rotate);
    native!(m, "Array#index", |i, r, a| {
        let items = arr(i, r)?.clone();
        if let Some(b) = &a.block {
            let rb = i.repeated_block(b);
            for (k, x) in items.iter().enumerate() {
                if rb
                    .call(i, smallvec::SmallVec::from([x.clone()]))?
                    .is_truthy()
                {
                    return Ok(Value::Int(k as i64));
                }
            }
            return Ok(Value::Nil);
        }
        Ok(position_equal(i, items.iter().cloned(), a.arg(0))?
            .map(|p| Value::Int(p as i64))
            .unwrap_or(Value::Nil))
    });
    native!(m, "Array#rindex", |i, r, a| {
        let items = arr(i, r)?.clone();
        if let Some(b) = &a.block {
            let rb = i.repeated_block(b);
            for (k, x) in items.iter().enumerate().rev() {
                if rb
                    .call(i, smallvec::SmallVec::from([x.clone()]))?
                    .is_truthy()
                {
                    return Ok(Value::Int(k as i64));
                }
            }
            return Ok(Value::Nil);
        }
        let n = items.len();
        Ok(position_equal(i, items.iter().rev().cloned(), a.arg(0))?
            .map(|p| Value::Int((n - 1 - p) as i64))
            .unwrap_or(Value::Nil))
    });
    native!(m, "Array#include?", |i, r, a| {
        let needle = a.arg(0);
        Ok(Value::Bool(match (&**arr_data(i, r)?, needle) {
            (ArrayData::Ints(xs), Value::Int(n)) => xs.contains(n),
            (ArrayData::Floats(xs), Value::Float(f)) => xs.contains(f),
            (data, _) => any_equal(i, data.iter(), needle)?,
        }))
    });
    native!(m, "Array#join", array_join);
    native!(m, "Array#sample", |i, r, a| {
        if let Some(n) = a.pos.first() {
            let n = int(i, n, "count")?;
            // As Ruby.
            let n = usize::try_from(n).map_err(|_| i.err_arg("negative sample number"))?;
            let shuffled = array_shuffle(i, r, Args::default())?;
            let shuffled = arr_data(i, &shuffled)?;
            return Ok(shuffled.slice(0, n.min(shuffled.len())));
        }
        let data = arr_data(i, r)?;
        Ok(if data.is_empty() {
            Value::Nil
        } else {
            let k = (super::random::next_random() % data.len() as u64) as usize;
            data.get(k).unwrap_or(Value::Nil)
        })
    });
    native!(m, "Array#shuffle", array_shuffle);
    native!(m, "Array#flatten", |i, r, a| {
        let depth = match a.pos.first() {
            Some(d) => int(i, d, "depth")?,
            None => -1,
        };
        let mut out = Vec::new();
        flatten_into(i, &arr(i, r)?, &mut out, depth)?;
        Ok(Value::array(out))
    });
    native!(m, "Array#compact", |i, r, _| {
        update(i, r, |v| v.retain(|x| !x.is_nil()))
    });
    native!(m, "Array#to_a", |_, r, _| Ok(r.clone()));
    native!(m, "Array#to_s", |i, r, _| Ok(Value::string(i.inspect(r)?)));
    native!(m, "Array#inspect", |i, r, _| Ok(Value::string(
        i.inspect(r)?
    )));
    native!(m, "Array#==", |i, r, a| {
        Ok(Value::Bool(array_eq(i, r, a.arg(0))?))
    });
    native!(m, "Array#hash", super::core_hash);
    native!(m, "Array#map", array_map);
    native!(m, "Array#select", array_select);
    native!(m, "Array#<=>", |i, r, a| {
        Ok(Value::Int(i.compare(r, a.arg(0))? as i64))
    });
    // Enumerable extensions
    native!(m, "Enumerable#sort", enum_sort);
    native!(m, "Enumerable#min", |i, r, a| enum_extreme(i, r, &a, true));
    native!(m, "Enumerable#max", |i, r, a| enum_extreme(i, r, &a, false));
    native!(m, "Enumerable#minmax", |i, r, a| {
        Ok(Value::array(vec![
            enum_extreme(i, r, &a, true)?,
            enum_extreme(i, r, &a, false)?,
        ]))
    });
    // Array::Builder
    native!(m, "Array::Builder.new", ab_new);
    // (`Array::Builder#<<` and `#push`: `fast.rs`, with `ab_push`.)
    native!(m, "Array::Builder#pop", |i, r, _| {
        Ok(ab(i, r)?.borrow_mut().pop().unwrap_or(Value::Nil))
    });
    native!(m, "Array::Builder#shift", |i, r, _| {
        let b = ab(i, r)?;
        let mut v = b.borrow_mut();
        Ok(if v.is_empty() {
            Value::Nil
        } else {
            v.remove(0)
        })
    });
    native!(m, "Array::Builder#unshift", |i, r, a| {
        ab(i, r)?.borrow_mut().insert(0, a.arg(0).clone());
        Ok(r.clone())
    });
    native!(m, "Array::Builder#insert", |i, r, a| {
        let b = ab(i, r)?;
        let idx = int(i, a.arg(0), "index")?;
        let mut v = b.borrow_mut();
        let n = v.len() as i64;
        let idx = if idx < 0 { n + idx + 1 } else { idx };
        if idx < 0 || idx > n {
            return Err(i.err_index("index out of range"));
        }
        v.insert(idx as usize, a.arg(1).clone());
        Ok(r.clone())
    });
    native!(m, "Array::Builder#concat", |i, r, a| {
        let items = collect(i, a.arg(0))?;
        ab(i, r)?.borrow_mut().extend(items);
        Ok(r.clone())
    });
    native!(m, "Array::Builder#[]?", |i, r, a| {
        Ok(index_opt(&ab(i, r)?.borrow(), int(i, a.arg(0), "index")?))
    });
    native!(m, "Array::Builder#[]=", ab_set);
    native!(m, "Array::Builder#size", |i, r, _| {
        Ok(Value::Int(ab(i, r)?.borrow().len() as i64))
    });
    native!(m, "Array::Builder#length", |i, r, _| {
        Ok(Value::Int(ab(i, r)?.borrow().len() as i64))
    });
    native!(m, "Array::Builder#empty?", |i, r, _| {
        Ok(Value::Bool(ab(i, r)?.borrow().is_empty()))
    });
    native!(m, "Array::Builder#include?", |i, r, a| {
        let items = ab(i, r)?.borrow().clone();
        Ok(Value::Bool(any_equal(i, items.into_iter(), a.arg(0))?))
    });
    native!(m, "Array::Builder#delete", |i, r, a| {
        // The elements are compared before the builder is borrowed
        // mutably: an element's `==` may read the builder.
        let items = ab(i, r)?.borrow().clone();
        let mut kept = Vec::with_capacity(items.len());
        for x in items {
            if !i.values_equal(&x, a.arg(0))? {
                kept.push(x);
            }
        }
        *ab(i, r)?.borrow_mut() = kept;
        Ok(r.clone())
    });
    native!(m, "Array::Builder#delete_at", |i, r, a| {
        let b = ab(i, r)?;
        let idx = int(i, a.arg(0), "index")?;
        let mut v = b.borrow_mut();
        let n = v.len() as i64;
        let idx = if idx < 0 { n + idx } else { idx };
        Ok(if idx < 0 || idx >= n {
            Value::Nil
        } else {
            v.remove(idx as usize)
        })
    });
    native!(m, "Array::Builder#clear", |i, r, _| {
        ab(i, r)?.borrow_mut().clear();
        Ok(r.clone())
    });
    native!(m, "Array::Builder#reverse!", |i, r, _| {
        ab(i, r)?.borrow_mut().reverse();
        Ok(r.clone())
    });
    native!(m, "Array::Builder#map!", |i, r, a| {
        let bl = block(i, &a)?;
        let b = ab(i, r)?;
        let items = b.borrow().clone();
        let mut out = Vec::with_capacity(items.len());
        let rb = i.repeated_block(&bl);
        for x in items {
            out.push(rb.call(i, smallvec::SmallVec::from([x]))?);
        }
        *b.borrow_mut() = out;
        Ok(r.clone())
    });
    native!(m, "Array::Builder#select!", |i, r, a| {
        let bl = block(i, &a)?;
        let b = ab(i, r)?;
        let items = b.borrow().clone();
        let mut out = Vec::new();
        let rb = i.repeated_block(&bl);
        for x in items {
            if rb
                .call(i, smallvec::SmallVec::from([x.clone()]))?
                .is_truthy()
            {
                out.push(x);
            }
        }
        *b.borrow_mut() = out;
        Ok(r.clone())
    });
    native!(m, "Array::Builder#reject!", |i, r, a| {
        let bl = block(i, &a)?;
        let b = ab(i, r)?;
        let items = b.borrow().clone();
        let mut out = Vec::new();
        let rb = i.repeated_block(&bl);
        for x in items {
            if !rb
                .call(i, smallvec::SmallVec::from([x.clone()]))?
                .is_truthy()
            {
                out.push(x);
            }
        }
        *b.borrow_mut() = out;
        Ok(r.clone())
    });
    native!(m, "Array::Builder#each", |i, r, a| {
        let b = block(i, &a)?;
        let items = ab(i, r)?.borrow().clone();
        let rb = i.repeated_block(&b);
        for x in items {
            rb.call(i, smallvec::SmallVec::from([x]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Array::Builder#each_with_index", |i, r, a| {
        let b = block(i, &a)?;
        let items = ab(i, r)?.borrow().clone();
        let rb = i.repeated_block(&b);
        for (k, x) in items.into_iter().enumerate() {
            rb.call(i, smallvec::SmallVec::from([x, Value::Int(k as i64)]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Array::Builder#to_a", |i, r, _| {
        Ok(Value::array(ab(i, r)?.borrow().clone()))
    });
    native!(m, "Array::Builder#drain", |i, r, _| {
        Ok(Value::array(std::mem::take(&mut *ab(i, r)?.borrow_mut())))
    });
    native!(m, "Array::Builder#snapshot", |i, r, _| {
        Ok(Value::array(ab(i, r)?.borrow().clone()))
    });
    native!(m, "Array::Builder#to_s", |i, r, _| {
        Ok(Value::string(i.inspect(r)?))
    });
    native!(m, "Array::Builder#inspect", |i, r, _| {
        Ok(Value::string(i.inspect(r)?))
    });
    // Hash
    native!(m, "Hash.new", |_, _, _| {
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(
            ValueMap::default(),
        ))))
    });
    native!(m, "Hash.build", hash_build);
    native!(m, "Hash#each", |i, r, a| {
        let b = block(i, &a)?;
        let h = hash(i, r)?.clone();
        let h = h.as_map();
        // A block that destructures gets the key and the value apart, as
        // `each_pair` gives them, without a `[k, v]` per entry (#993).
        if i.spreads_pair(&b) {
            let rb = i.repeated_block(&b);
            for (k, v) in h.iter() {
                rb.call(i, smallvec::SmallVec::from([k.clone(), v.clone()]))?;
            }
            return Ok(Value::Nil);
        }
        super::each_value(
            i,
            h.iter()
                .map(|(k, v)| Value::array(vec![k.clone(), v.clone()])),
            &b,
        )?;
        Ok(Value::Nil)
    });
    native!(m, "Hash#each_pair", |i, r, a| {
        let b = block(i, &a)?;
        let h = hash(i, r)?.clone();
        let h = h.as_map();
        match i.block_caller(&b) {
            Some(caller) => {
                for (k, v) in h.iter() {
                    caller.call(&[k.clone(), v.clone()])?;
                }
            }
            None => {
                for (k, v) in h.iter() {
                    i.call_block(&b, smallvec::SmallVec::from([k.clone(), v.clone()]))?;
                }
            }
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash#each_key", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for k in hash(i, r)?.as_map().keys() {
            rb.call(i, smallvec::SmallVec::from([k.clone()]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash#each_value", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for v in hash(i, r)?.as_map().values() {
            rb.call(i, smallvec::SmallVec::from([v.clone()]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash#fetch", hash_fetch);
    native!(m, "Hash#dig", |i, r, a| {
        Ok(hash(i, r)?.get(a.arg(0)).unwrap_or(Value::Nil))
    });
    native!(m, "Hash#value?", |i, r, a| {
        let map = hash(i, r)?.as_map();
        Ok(Value::Bool(any_equal(i, map.values().cloned(), a.arg(0))?))
    });
    native!(m, "Hash#key", |i, r, a| {
        let map = hash(i, r)?.as_map();
        for (k, v) in map.iter() {
            if i.values_equal(v, a.arg(0))? {
                return Ok(k.clone());
            }
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash#keys", |i, r, _| {
        Ok(Value::array(hash(i, r)?.as_map().keys().cloned().collect()))
    });
    native!(m, "Hash#values", |i, r, _| {
        Ok(Value::array(
            hash(i, r)?.as_map().values().cloned().collect(),
        ))
    });
    native!(m, "Hash#put", |i, r, a| {
        hash_update_data(i, r, |h| {
            h.insert(a.arg(0).clone(), a.arg(1).clone());
        })
    });
    native!(m, "Hash#delete", |i, r, a| {
        hash_update_data(i, r, |h| {
            h.shift_remove(a.arg(0));
        })
    });
    native!(m, "Hash#merge", hash_merge);
    native!(m, "Hash#update", hash_update_key);
    native!(m, "Hash#select", |i, r, a| hash_filter(i, r, a, true));
    native!(m, "Hash#reject", |i, r, a| hash_filter(i, r, a, false));
    native!(m, "Hash#transform_values", |i, r, a| {
        let b = block(i, &a)?;
        let mut out = ValueMap::default();
        let rb = i.repeated_block(&b);
        for (k, v) in hash(i, r)?.as_map().iter() {
            out.insert(
                k.clone(),
                rb.call(i, smallvec::SmallVec::from([v.clone()]))?,
            );
        }
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(out))))
    });
    native!(m, "Hash#transform_keys", |i, r, a| {
        let b = block(i, &a)?;
        let mut out = ValueMap::default();
        let rb = i.repeated_block(&b);
        for (k, v) in hash(i, r)?.as_map().iter() {
            out.insert(
                rb.call(i, smallvec::SmallVec::from([k.clone()]))?,
                v.clone(),
            );
        }
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(out))))
    });
    native!(m, "Hash#invert", |i, r, _| {
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(
            hash(i, r)?
                .as_map()
                .iter()
                .map(|(k, v)| (v.clone(), k.clone()))
                .collect::<crate::value::ValueMap>(),
        ))))
    });
    native!(m, "Hash#to_a", |i, r, _| {
        Ok(Value::array(
            hash(i, r)?
                .as_map()
                .iter()
                .map(|(k, v)| Value::array(vec![k.clone(), v.clone()]))
                .collect(),
        ))
    });
    native!(m, "Hash#to_h", |_, r, _| Ok(r.clone()));
    native!(m, "Hash#to_s", |i, r, _| Ok(Value::string(i.inspect(r)?)));
    native!(m, "Hash#inspect", |i, r, _| Ok(Value::string(
        i.inspect(r)?
    )));
    native!(m, "Hash#==", |i, r, a| Ok(Value::Bool(hash_eq(
        i,
        r,
        a.arg(0)
    )?)));
    native!(m, "Hash#hash", super::core_hash);
    // Hash::Builder
    native!(m, "Hash::Builder.new", |_, _, _| {
        Ok(Value::HashBuilder(Value::hash_builder(ValueMap::default())))
    });
    native!(m, "Hash::Builder#[]", |i, r, a| {
        match read(i, hb(i, r)?)?.get(a.arg(0)) {
            Some(v) => Ok(v.clone()),
            None => Err(i.raise(
                i.program.exc.key_error,
                &format!("key not found: {}", i.inspect(a.arg(0))?),
            )),
        }
    });
    native!(m, "Hash::Builder#[]?", |i, r, a| {
        Ok(read(i, hb(i, r)?)?
            .get(a.arg(0))
            .cloned()
            .unwrap_or(Value::Nil))
    });
    native!(m, "Hash::Builder#[]=", |i, r, a| {
        if keys::is_custom(a.arg(0)) {
            builder_put(i, hb(i, r)?, a.arg(0).clone(), a.arg(1).clone())?;
        } else {
            write(i, hb(i, r)?)?.insert(a.arg(0).clone(), a.arg(1).clone());
        }
        Ok(a.arg(1).clone())
    });
    native!(m, "Hash::Builder#store", |i, r, a| {
        if keys::is_custom(a.arg(0)) {
            builder_put(i, hb(i, r)?, a.arg(0).clone(), a.arg(1).clone())?;
        } else {
            write(i, hb(i, r)?)?.insert(a.arg(0).clone(), a.arg(1).clone());
        }
        Ok(a.arg(1).clone())
    });
    native!(m, "Hash::Builder#delete", |i, r, a| {
        if keys::is_custom(a.arg(0)) {
            return Ok(builder_remove(i, hb(i, r)?, a.arg(0))?.unwrap_or(Value::Nil));
        }
        Ok(write(i, hb(i, r)?)?
            .shift_remove(a.arg(0))
            .unwrap_or(Value::Nil))
    });
    native!(m, "Hash::Builder#key?", |i, r, a| {
        Ok(Value::Bool(read(i, hb(i, r)?)?.contains_key(a.arg(0))))
    });
    native!(m, "Hash::Builder#keys", |i, r, _| {
        Ok(Value::array(read(i, hb(i, r)?)?.keys().cloned().collect()))
    });
    native!(m, "Hash::Builder#values", |i, r, _| {
        Ok(Value::array(
            read(i, hb(i, r)?)?.values().cloned().collect(),
        ))
    });
    native!(m, "Hash::Builder#size", |i, r, _| {
        Ok(Value::Int(read(i, hb(i, r)?)?.len() as i64))
    });
    native!(m, "Hash::Builder#empty?", |i, r, _| {
        Ok(Value::Bool(read(i, hb(i, r)?)?.is_empty()))
    });
    native!(m, "Hash::Builder#clear", |i, r, _| {
        write(i, hb(i, r)?)?.clear();
        Ok(r.clone())
    });
    native!(m, "Hash::Builder#each", |i, r, a| {
        let b = block(i, &a)?;
        let items: Vec<(Value, Value)> = read(i, hb(i, r)?)?
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        // (A block that destructures: the key and the value apart, #993.)
        if i.spreads_pair(&b) {
            let rb = i.repeated_block(&b);
            for (k, v) in items {
                rb.call(i, smallvec::SmallVec::from([k, v]))?;
            }
            return Ok(Value::Nil);
        }
        for (k, v) in items {
            i.call_block(&b, smallvec::SmallVec::from([Value::array(vec![k, v])]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash::Builder#drain", |i, r, _| {
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(
            std::mem::take(&mut *write(i, hb(i, r)?)?),
        ))))
    });
    native!(m, "Hash::Builder#to_h", |i, r, _| {
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(
            read(i, hb(i, r)?)?.clone(),
        ))))
    });
    native!(m, "Hash::Builder#snapshot", |i, r, _| {
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(
            read(i, hb(i, r)?)?.clone(),
        ))))
    });
    native!(m, "Hash::Builder#to_s", |i, r, _| {
        Ok(Value::string(i.inspect(r)?))
    });
    native!(m, "Hash::Builder#inspect", |i, r, _| {
        Ok(Value::string(i.inspect(r)?))
    });
    // Set
    native!(m, "Set.new", |_, _, _| {
        Ok(Value::Set(Rc::new(ValueSet::default())))
    });
    native!(m, "Set.[]", |_, _, a| {
        Ok(Value::Set(Rc::new(
            a.pos.into_owned().into_iter().collect(),
        )))
    });
    native!(m, "Set.build", set_build);
    native!(m, "Set#each", |i, r, a| {
        let b = block(i, &a)?;
        let s = set(i, r)?.clone();
        super::each_value(i, s.iter().cloned(), &b)?;
        Ok(Value::Nil)
    });
    native!(m, "Set#add", |i, r, a| {
        set_update(i, r, |s| {
            s.insert(a.arg(0).clone());
        })
    });
    native!(m, "Set#delete", |i, r, a| {
        set_update(i, r, |s| {
            s.shift_remove(a.arg(0));
        })
    });
    native!(m, "Set#size", |i, r, _| {
        Ok(Value::Int(set(i, r)?.len() as i64))
    });
    native!(m, "Set#length", |i, r, _| {
        Ok(Value::Int(set(i, r)?.len() as i64))
    });
    native!(m, "Set#empty?", |i, r, _| {
        Ok(Value::Bool(set(i, r)?.is_empty()))
    });
    native!(m, "Set#|", |i, r, a| {
        let other = set(i, a.arg(0))?;
        set_update(i, r, |s| s.extend(other.iter().cloned()))
    });
    native!(m, "Set#&", |i, r, a| {
        let other = set(i, a.arg(0))?;
        set_update(i, r, |s| s.retain(|x| other.contains(x)))
    });
    native!(m, "Set#-", |i, r, a| {
        let other = set(i, a.arg(0))?;
        set_update(i, r, |s| s.retain(|x| !other.contains(x)))
    });
    native!(m, "Set#^", |i, r, a| {
        let other = set(i, a.arg(0))?;
        let mine = set(i, r)?;
        let out: ValueSet = mine
            .iter()
            .filter(|x| !other.contains(x))
            .chain(other.iter().filter(|x| !mine.contains(x)))
            .cloned()
            .collect();
        Ok(Value::Set(Rc::new(out)))
    });
    native!(m, "Set#subset?", |i, r, a| {
        let other = set(i, a.arg(0))?;
        Ok(Value::Bool(set(i, r)?.iter().all(|x| other.contains(x))))
    });
    native!(m, "Set#superset?", |i, r, a| {
        let other = set(i, a.arg(0))?;
        let mine = set(i, r)?;
        Ok(Value::Bool(other.iter().all(|x| mine.contains(x))))
    });
    native!(m, "Set#to_a", |i, r, _| {
        Ok(Value::array(set(i, r)?.iter().cloned().collect()))
    });
    native!(m, "Set#to_s", |i, r, _| Ok(Value::string(i.inspect(r)?)));
    native!(m, "Set#inspect", |i, r, _| Ok(Value::string(i.inspect(r)?)));
    native!(m, "Set#==", |_, r, a| Ok(Value::Bool(r == a.arg(0))));
    native!(m, "Set#hash", super::core_hash);
    // Set::Builder
    native!(m, "Set::Builder.new", |_, _, _| {
        Ok(Value::SetBuilder(Value::set_builder(ValueSet::default())))
    });
    native!(m, "Set::Builder#<<", |i, r, a| {
        if keys::is_custom(a.arg(0)) {
            set_builder_put(i, sb(i, r)?, a.arg(0).clone())?;
        } else {
            write(i, sb(i, r)?)?.insert(a.arg(0).clone());
        }
        Ok(r.clone())
    });
    native!(m, "Set::Builder#add", |i, r, a| {
        if keys::is_custom(a.arg(0)) {
            set_builder_put(i, sb(i, r)?, a.arg(0).clone())?;
        } else {
            write(i, sb(i, r)?)?.insert(a.arg(0).clone());
        }
        Ok(r.clone())
    });
    native!(m, "Set::Builder#delete", |i, r, a| {
        if keys::is_custom(a.arg(0)) {
            set_builder_remove(i, sb(i, r)?, a.arg(0))?;
        } else {
            write(i, sb(i, r)?)?.shift_remove(a.arg(0));
        }
        Ok(r.clone())
    });
    native!(m, "Set::Builder#include?", |i, r, a| {
        Ok(Value::Bool(read(i, sb(i, r)?)?.contains(a.arg(0))))
    });
    native!(m, "Set::Builder#size", |i, r, _| {
        Ok(Value::Int(read(i, sb(i, r)?)?.len() as i64))
    });
    native!(m, "Set::Builder#empty?", |i, r, _| {
        Ok(Value::Bool(read(i, sb(i, r)?)?.is_empty()))
    });
    native!(m, "Set::Builder#each", |i, r, a| {
        let b = block(i, &a)?;
        let items: Vec<Value> = read(i, sb(i, r)?)?.iter().cloned().collect();
        let rb = i.repeated_block(&b);
        for x in items {
            rb.call(i, smallvec::SmallVec::from([x]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Set::Builder#drain", |i, r, _| {
        Ok(Value::Set(Rc::new(std::mem::take(&mut *write(
            i,
            sb(i, r)?,
        )?))))
    });
    native!(m, "Set::Builder#to_set", |i, r, _| {
        Ok(Value::Set(Rc::new(read(i, sb(i, r)?)?.clone())))
    });
    native!(m, "Set::Builder#to_a", |i, r, _| {
        Ok(Value::array(read(i, sb(i, r)?)?.iter().cloned().collect()))
    });
    native!(m, "Set::Builder#to_s", |i, r, _| {
        Ok(Value::string(i.inspect(r)?))
    });
    native!(m, "Set::Builder#inspect", |i, r, _| {
        Ok(Value::string(i.inspect(r)?))
    });
    // Range
    native!(m, "Range#each", |i, r, a| {
        if a.block.is_none() {
            return super::numeric::enumerator(i, r, "Range#each", vec![]);
        }
        range_each(i, r, a)
    });
    native!(m, "Range#begin", |i, r, _| Ok(range(i, r)?.lo.clone()));
    native!(m, "Range#end", |i, r, _| Ok(range(i, r)?.hi.clone()));
    // As Ruby: the bounds, included or not, and `RangeError` for a
    // missing one.
    native!(m, "Range#first", |i, r, _| match &range(i, r)?.lo {
        Value::Nil => Err(i.raise(
            i.program.exc.range_error,
            "cannot get the first element of beginless range",
        )),
        lo => Ok(lo.clone()),
    });
    native!(m, "Range#last", |i, r, _| match &range(i, r)?.hi {
        Value::Nil => Err(i.raise(
            i.program.exc.range_error,
            "cannot get the last element of endless range",
        )),
        hi => Ok(hi.clone()),
    });
    native!(m, "Range#exclude_end?", |i, r, _| {
        Ok(Value::Bool(range(i, r)?.exclusive))
    });
    native!(m, "Range#include?", |i, r, a| {
        Ok(Value::Bool(i.range_covers(range(i, r)?, a.arg(0))?))
    });
    native!(m, "Range#cover?", |i, r, a| {
        Ok(Value::Bool(i.range_covers(range(i, r)?, a.arg(0))?))
    });
    native!(m, "Range#size", |i, r, _| {
        // Declared for an `Int` range only (`extension Range[T <: Int]`):
        // computed, not collected.
        let rg = range(i, r)?;
        if let (Value::Int(lo), Value::Int(hi)) = (&rg.lo, &rg.hi) {
            let end = if rg.exclusive {
                *hi as i128
            } else {
                *hi as i128 + 1
            };
            let n = (end - *lo as i128).max(0);
            return i64::try_from(n)
                .map(Value::Int)
                .map_err(|_| i.err_overflow());
        }
        Err(i.err_type("cannot count an endless or beginless range"))
    });
    native!(m, "Range#step", |i, r, a| {
        if a.block.is_none() {
            return super::numeric::enumerator(i, r, "Range#step", a.pos.to_vec());
        }
        range_step(i, r, a)
    });
    native!(m, "Range#to_a", |i, r, _| {
        Ok(Value::array(range_to_vec(i, range(i, r)?)?))
    });
    native!(m, "Range#to_s", |i, r, _| Ok(Value::string(
        i.to_s(r)?.into_owned()
    )));
    native!(m, "Range#inspect", |i, r, _| Ok(Value::string(
        i.inspect(r)?
    )));
    native!(m, "Range#==", |_, r, a| Ok(Value::Bool(r == a.arg(0))));
    native!(m, "Range#hash", super::core_hash);
    // Enumerator
    native!(m, "Enumerator#each", enumerator_each);
    native!(m, "Enumerator#next", enumerator_next);
    native!(m, "Enumerator#size", |i, r, _| {
        if !matches!(r, Value::Enumerator(_)) {
            return Err(super::steps::undefined(i, r, "size"));
        }
        Ok(Value::Int(collect(i, r)?.len() as i64))
    });
    native!(m, "Enumerator#with_index", |i, r, a| {
        let b = block(i, &a)?;
        let offset = match a.pos.first() {
            Some(o) => int(i, o, "offset")?,
            None => 0,
        };
        let items = collect(i, r)?;
        let mut out = Vec::with_capacity(items.len());
        let rb = i.repeated_block(&b);
        for (k, x) in items.into_iter().enumerate() {
            out.push(rb.call(
                i,
                smallvec::SmallVec::from([x, Value::Int(k as i64 + offset)]),
            )?);
        }
        Ok(Value::array(out))
    });
}

// ----- helpers ---------------------------------------------------------------------

/// The elements of an array as boxed values (borrowed when stored so).
pub(super) fn arr<'a>(
    interp: &Interp,
    v: &'a Value,
) -> Result<std::borrow::Cow<'a, [Value]>, Flow> {
    match v {
        Value::Array(a) => Ok(a.values()),
        _ => Err(interp.err_type(&format!("expected an Array, got {}", interp.class_name(v)))),
    }
}

/// The array itself.
pub(super) fn arr_data<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<ArrayData>, Flow> {
    match v {
        Value::Array(a) => Ok(a),
        _ => Err(interp.err_type(&format!("expected an Array, got {}", interp.class_name(v)))),
    }
}

pub(super) fn ab<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<RefCell<Vec<Value>>>, Flow> {
    match v {
        Value::ArrayBuilder(a) => Ok(a),
        _ => Err(interp.err_type("expected an Array::Builder")),
    }
}

pub(super) fn hash<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<HashData>, Flow> {
    match v {
        Value::Hash(h) => Ok(h),
        _ => Err(interp.err_type(&format!("expected a Hash, got {}", interp.class_name(v)))),
    }
}

pub(super) fn hb<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<RefCell<ValueMap>>, Flow> {
    match v {
        Value::HashBuilder(h) => Ok(h),
        _ => Err(interp.err_type("expected a Hash::Builder")),
    }
}

pub(super) fn set<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<ValueSet>, Flow> {
    match v {
        Value::Set(s) => Ok(s),
        _ => Err(interp.err_type(&format!("expected a Set, got {}", interp.class_name(v)))),
    }
}

/// Updates of one key in place, for a key whose own `==` or `hash` may
/// run (`keys::is_custom`): the key is hashed once and looked up while
/// the table is only read, then placed or taken out without hashing or
/// comparing again, so that what those methods raise leaves the table as
/// it was, and a method that reads the builder being updated works.
pub(super) fn map_put(m: &mut ValueMap, k: Value, v: Value) -> Result<Option<Value>, Flow> {
    let h = keys::table_hash(&k)?;
    let at = keys::find(m, h, &k)?;
    Ok(keys::place(m, h, at, k, v))
}

/// `map_put`'s removal.
pub(super) fn map_remove(m: &mut ValueMap, k: &Value) -> Result<Option<Value>, Flow> {
    let h = keys::table_hash(k)?;
    Ok(keys::find(m, h, k)?.and_then(|i| m.shift_remove_index(i).map(|(_, v)| v)))
}

/// `map_put` for a set: whether the member is new.
pub(super) fn set_put(s: &mut ValueSet, k: Value) -> Result<bool, Flow> {
    let h = keys::table_hash(&k)?;
    let at = keys::find(&s.0, h, &k)?;
    keys::place(&mut s.0, h, at, k, ());
    Ok(at.is_none())
}

/// `map_remove` for a set: whether it was a member.
pub(super) fn set_remove(s: &mut ValueSet, k: &Value) -> Result<bool, Flow> {
    let h = keys::table_hash(k)?;
    Ok(keys::find(&s.0, h, k)?.is_some_and(|i| s.shift_remove_index(i).is_some()))
}

/// `map_put` on a `Hash::Builder`: looked up under a read borrow, placed
/// under a write one.
pub(super) fn builder_put(
    interp: &Interp,
    b: &RefCell<ValueMap>,
    k: Value,
    v: Value,
) -> Result<Option<Value>, Flow> {
    let h = keys::table_hash(&k)?;
    let at = keys::find(&*read(interp, b)?, h, &k)?;
    Ok(keys::place(&mut *write(interp, b)?, h, at, k, v))
}

/// `map_remove` on a `Hash::Builder`.
pub(super) fn builder_remove(
    interp: &Interp,
    b: &RefCell<ValueMap>,
    k: &Value,
) -> Result<Option<Value>, Flow> {
    let h = keys::table_hash(k)?;
    let at = keys::find(&*read(interp, b)?, h, k)?;
    Ok(match at {
        Some(i) => write(interp, b)?.shift_remove_index(i).map(|(_, v)| v),
        None => None,
    })
}

/// `set_put` on a `Set::Builder`.
pub(super) fn set_builder_put(
    interp: &Interp,
    b: &RefCell<ValueSet>,
    k: Value,
) -> Result<bool, Flow> {
    let h = keys::table_hash(&k)?;
    let at = keys::find(&read(interp, b)?.0, h, &k)?;
    keys::place(&mut write(interp, b)?.0, h, at, k, ());
    Ok(at.is_none())
}

/// `set_remove` on a `Set::Builder`.
pub(super) fn set_builder_remove(
    interp: &Interp,
    b: &RefCell<ValueSet>,
    k: &Value,
) -> Result<bool, Flow> {
    let h = keys::table_hash(k)?;
    let at = keys::find(&read(interp, b)?.0, h, k)?;
    Ok(match at {
        Some(i) => write(interp, b)?.shift_remove_index(i).is_some(),
        None => false,
    })
}

/// A builder's contents to read, or the error that it is being changed:
/// a key's own `==` or `hash` runs while a builder's table is in use, and
/// may reach the same builder (`crate::keys`).
pub(super) fn read<'a, T>(
    interp: &Interp,
    cell: &'a RefCell<T>,
) -> Result<std::cell::Ref<'a, T>, Flow> {
    cell.try_borrow().map_err(|_| in_use(interp))
}

/// A builder's contents to change (see `read`).
pub(super) fn write<'a, T>(
    interp: &Interp,
    cell: &'a RefCell<T>,
) -> Result<std::cell::RefMut<'a, T>, Flow> {
    cell.try_borrow_mut().map_err(|_| in_use(interp))
}

fn in_use(interp: &Interp) -> Flow {
    interp.raise(
        interp.program.exc.runtime_error,
        "the builder is in use: a key's `==` or `hash` used it while it was being looked up or changed",
    )
}

pub(super) fn sb<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<RefCell<ValueSet>>, Flow> {
    match v {
        Value::SetBuilder(s) => Ok(s),
        _ => Err(interp.err_type("expected a Set::Builder")),
    }
}

pub(super) fn range<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<RangeVal>, Flow> {
    match v {
        Value::Range(r) => Ok(r),
        _ => Err(interp.err_type("expected a Range")),
    }
}

/// Produce a new array by modifying a copy (in place when unique).
pub(super) fn update(interp: &Interp, recv: &Value, f: impl FnOnce(&mut Vec<Value>)) -> EvalResult {
    let mut rc = arr_data(interp, recv)?.clone();
    // `recv` holds one reference, `rc` another; `make_mut` copies when a
    // third party holds the array.
    crate::value::unique_mut(&mut rc).with_values(f);
    Ok(Value::Array(rc))
}

pub(super) fn hash_update(
    interp: &Interp,
    recv: &Value,
    f: impl FnOnce(&mut ValueMap),
) -> EvalResult {
    let mut rc = hash(interp, recv)?.clone();
    crate::value::unique_mut(&mut rc).with_values(f);
    Ok(Value::Hash(rc))
}

/// `hash_update` on the storage itself (an `Int`-to-`Int` hash stays
/// unboxed).
pub(super) fn hash_update_data(
    interp: &Interp,
    recv: &Value,
    f: impl FnOnce(&mut HashData),
) -> EvalResult {
    let mut rc = hash(interp, recv)?.clone();
    f(crate::value::unique_mut(&mut rc));
    Ok(Value::Hash(rc))
}

pub(super) fn set_update(
    interp: &Interp,
    recv: &Value,
    f: impl FnOnce(&mut ValueSet),
) -> EvalResult {
    let mut rc = set(interp, recv)?.clone();
    f(crate::value::unique_mut(&mut rc));
    Ok(Value::Set(rc))
}

/// `items[i]` with negative indices from the end, nil out of range.
pub(super) fn index_data(items: &ArrayData, i: i64) -> Value {
    let n = items.len() as i64;
    let i = if i < 0 { n + i } else { i };
    if i < 0 || i >= n {
        Value::Nil
    } else {
        items.get(i as usize).unwrap_or(Value::Nil)
    }
}

pub(super) fn index_opt(items: &[Value], i: i64) -> Value {
    let n = items.len() as i64;
    let i = if i < 0 { n + i } else { i };
    if i < 0 || i >= n {
        Value::Nil
    } else {
        items[i as usize].clone()
    }
}

/// Flatten nested arrays `depth` levels deep (negative: fully).
/// `items` flattened `depth` levels (all, when negative) into `out`; a
/// `SystemStackError` for one nested too deeply to walk on this stack
/// (#923), as `inspect` and `==` raise (#437).
pub(super) fn flatten_into(
    interp: &Interp,
    items: &[Value],
    out: &mut Vec<Value>,
    depth: i64,
) -> Result<(), Flow> {
    if crate::sched::stack_exhausted() {
        return Err(interp.too_deep("flatten"));
    }
    #[cfg(target_family = "wasm")]
    let Some(_depth) = crate::coro::Depth::enter() else {
        return Err(interp.too_deep("flatten"));
    };
    for x in items {
        match x {
            Value::Array(a) if depth != 0 => flatten_into(interp, &a.values(), out, depth - 1)?,
            other => out.push(other.clone()),
        }
    }
    Ok(())
}

/// Whether an element of `items` is `==` to `needle`, by the element's
/// own `==` (`Interp::values_equal`), as `include?` and `Hash#value?`
/// compare in Ruby.
pub(super) fn any_equal(
    interp: &Interp,
    items: impl Iterator<Item = Value>,
    needle: &Value,
) -> Result<bool, Flow> {
    for x in items {
        if interp.values_equal(&x, needle)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The position of the first element of `items` that is `==` to `needle`,
/// by the element's own `==`.
pub(super) fn position_equal(
    interp: &Interp,
    items: impl Iterator<Item = Value>,
    needle: &Value,
) -> Result<Option<usize>, Flow> {
    for (k, x) in items.enumerate() {
        if interp.values_equal(&x, needle)? {
            return Ok(Some(k));
        }
    }
    Ok(None)
}

/// For each element of the array `recv`, whether it is not `==` to
/// `value`: what `delete` keeps. Computed before the array is updated,
/// since an element's `==` may raise.
fn kept_by_equality(interp: &Interp, recv: &Value, value: &Value) -> Result<Vec<bool>, Flow> {
    let data = arr_data(interp, recv)?;
    let mut keep = Vec::with_capacity(data.len());
    for x in data.iter() {
        keep.push(!interp.values_equal(&x, value)?);
    }
    Ok(keep)
}

/// `Hash#==`: the same keys (as keys compare), and each key's values `==`
/// by the value's own `==`, as `Array#==` compares elements.
fn hash_eq(interp: &Interp, a: &Value, b: &Value) -> Result<bool, Flow> {
    let (Value::Hash(x), Value::Hash(y)) = (a, b) else {
        return Ok(false);
    };
    // The same table is equal to itself, whatever its values.
    if Rc::ptr_eq(x, y) {
        return Ok(true);
    }
    if x.len() != y.len() {
        return Ok(false);
    }
    if let (HashData::Ints(a), HashData::Ints(b)) = (&**x, &**y) {
        return Ok(a == b);
    }
    let xm = x.as_map();
    for (k, v) in xm.iter() {
        match y.get(k) {
            Some(w) if interp.values_equal(v, &w)? => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn array_eq(interp: &Interp, a: &Value, b: &Value) -> Result<bool, Flow> {
    let (Value::Array(x), Value::Array(y)) = (a, b) else {
        return Ok(false);
    };
    if x.len() != y.len() {
        return Ok(false);
    }
    for (p, q) in x.iter().zip(y.iter()) {
        if !interp.values_equal(&p, &q)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// ----- Array -------------------------------------------------------------------------

/// The most elements `Array.new(n) { }` reserves before its block has
/// run: 64 Ki elements (1 MiB of values).
const RESERVE_AT_MOST: usize = 1 << 16;

fn array_new(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    match (args.pos.first(), &args.block) {
        (None, _) => Ok(Value::array(vec![])),
        (Some(n), Some(b)) => {
            let n = int(interp, n, "size")?.max(0);
            // Room for at most `RESERVE_AT_MOST` up front, the rest as the
            // block fills it: a count from input far beyond what is filled
            // (a block that raises, a reader out of input) is not asked of
            // the allocator at once, where a failure aborts (#1140).
            let mut out = Vec::with_capacity((n as usize).min(RESERVE_AT_MOST));
            let rb = interp.repeated_block(b);
            for i in 0..n {
                out.push(rb.call(interp, smallvec::SmallVec::from([Value::Int(i)]))?);
            }
            Ok(Value::array(out))
        }
        (Some(_), None) => Err(interp.err_arg("Array.new(size) needs a block")),
    }
}

fn array_build(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let builder = Value::array_builder(Vec::new());
    interp.call_block(
        &b,
        smallvec::SmallVec::from([Value::ArrayBuilder(builder.clone())]),
    )?;
    let items = std::mem::take(&mut *builder.borrow_mut());
    Ok(Value::array(items))
}

fn array_each(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let items = arr(interp, recv)?.clone();
    super::each_value(interp, items.iter().cloned(), &b)?;
    Ok(Value::Nil)
}

pub(super) fn array_index(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let data = arr_data(interp, recv)?;
    match args.arg(0) {
        Value::Int(i) => {
            let n = data.len() as i64;
            let idx = if *i < 0 { n + i } else { *i };
            if idx < 0 || idx >= n {
                return Err(interp.err_index(&format!("index {i} out of bounds (size {n})")));
            }
            Ok(data.get(idx as usize).unwrap_or(Value::Nil))
        }
        Value::Range(r) => match super::string::range_bounds(interp, r, data.len())? {
            Some((st, en)) => Ok(data.slice(st, en)),
            None => Err(interp.err_index("range out of bounds")),
        },
        other => Err(interp.err_type(&format!(
            "Array#[] takes an Int or Range, got {}",
            interp.class_name(other)
        ))),
    }
}

// The array's elements are read where they are: taking its values would
// copy a whole array stored unboxed or as references, for one element.
fn array_first(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let data = arr_data(interp, recv)?;
    match args.pos.first() {
        None => Ok(data.get(0).unwrap_or(Value::Nil)),
        Some(n) => {
            let n = count(interp, n)?;
            Ok(data.slice(0, n.min(data.len())))
        }
    }
}

fn array_last(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let data = arr_data(interp, recv)?;
    match args.pos.first() {
        None => Ok(data
            .len()
            .checked_sub(1)
            .and_then(|k| data.get(k))
            .unwrap_or(Value::Nil)),
        Some(n) => {
            let n = count(interp, n)?;
            Ok(data.slice(data.len().saturating_sub(n), data.len()))
        }
    }
}

/// The `n` of `first(n)`/`last(n)`: `ArgumentError` when negative, as in
/// Ruby.
pub(super) fn count(interp: &Interp, n: &Value) -> Result<usize, Flow> {
    let n = int(interp, n, "count")?;
    usize::try_from(n).map_err(|_| interp.err_arg("negative array size"))
}

fn array_insert(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let idx = int(interp, args.arg(0), "index")?;
    let value = args.arg(1).clone();
    let n = arr_data(interp, recv)?.len() as i64;
    let idx = if idx < 0 { n + idx + 1 } else { idx };
    if idx < 0 || idx > n {
        return Err(interp.err_index("index out of bounds"));
    }
    update(interp, recv, |v| v.insert(idx as usize, value))
}

fn array_set(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let idx = int(interp, args.arg(0), "index")?;
    let value = args.arg(1).clone();
    let n = arr_data(interp, recv)?.len() as i64;
    let idx = if idx < 0 { n + idx } else { idx };
    if idx < 0 || idx >= n {
        return Err(interp.err_index("index out of bounds"));
    }
    update(interp, recv, |v| v[idx as usize] = value)
}

fn array_delete_at(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let idx = int(interp, args.arg(0), "index")?;
    let n = arr_data(interp, recv)?.len() as i64;
    let idx = if idx < 0 { n + idx } else { idx };
    if idx < 0 || idx >= n {
        return Ok(recv.clone());
    }
    update(interp, recv, |v| {
        v.remove(idx as usize);
    })
}

fn array_rotate(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let n = match args.pos.first() {
        Some(v) => int(interp, v, "count")?,
        None => 1,
    };
    update(interp, recv, |v| {
        if !v.is_empty() {
            let len = v.len() as i64;
            let k = ((n % len) + len) % len;
            v.rotate_left(k as usize);
        }
    })
}

fn array_join(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let sep = match args.pos.first() {
        Some(s) => string(interp, s, "separator")?.to_string(),
        None => String::new(),
    };
    let mut parts = Vec::new();
    for x in arr(interp, recv)?.iter() {
        parts.push(interp.to_s(x)?.to_string());
    }
    Ok(Value::string(parts.join(&sep)))
}

fn array_shuffle(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    update(interp, recv, |v| {
        for i in (1..v.len()).rev() {
            let j = (super::random::next_random() % (i as u64 + 1)) as usize;
            v.swap(i, j);
        }
    })
}

fn array_map(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let items = arr(interp, recv)?.clone();
    Ok(Value::array(super::map_values(
        interp,
        items.iter().cloned(),
        &b,
    )?))
}

fn array_select(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let items = arr(interp, recv)?.clone();
    let mut out = Vec::new();
    match interp.block_caller(&b) {
        Some(caller) => {
            for x in items.iter() {
                if caller.call(std::slice::from_ref(x))?.is_truthy() {
                    out.push(x.clone());
                }
            }
        }
        None => {
            let rb = interp.repeated_block(&b);
            for x in items.iter() {
                if rb
                    .call(interp, smallvec::SmallVec::from([x.clone()]))?
                    .is_truthy()
                {
                    out.push(x.clone());
                }
            }
        }
    }
    Ok(Value::array(out))
}

/// Sort an array of `[key, value]` pairs by key (`Enumerable#sort_pairs`,
/// private, for `sort_by`).
pub(super) fn enum_sort_pairs(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let mut items: Vec<Value> = arr(interp, args.arg(0))?.iter().cloned().collect();
    // (`K <: Comparable[K]`: a witness, `compare_with`, #579.)
    interp.sort_compared_by(&mut items, |pair| match pair {
        Value::Array(p) => p.get(0).unwrap_or(Value::Nil),
        _ => Value::Nil,
    })?;
    Ok(Value::array(items))
}

pub(super) fn enum_sort(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    // Unboxed numbers sort as such.
    if args.block.is_none() {
        if let Value::Array(a) = recv {
            match &**a {
                ArrayData::Ints(xs) => {
                    let mut xs = xs.clone();
                    xs.sort_unstable();
                    return Ok(Value::ints(xs));
                }
                ArrayData::Floats(xs) => {
                    let mut xs = xs.clone();
                    xs.sort_by(|a, b| crate::interp::float_order(*a, *b));
                    return Ok(Value::floats(xs));
                }
                ArrayData::Values(_) | ArrayData::Objects(_) => {}
            }
        }
    }
    let mut items = collect(interp, recv)?;
    match &args.block {
        None => interp.sort_compared(&mut items)?,
        Some(b) => {
            let rb = interp.repeated_block(b);
            interp.sort_values(&mut items, |x, y| block_ordering(interp, &rb, x, y))?
        }
    }
    Ok(Value::array(items))
}

/// The ordering a comparator block (`{ |a, b| ... }`) returns, the block
/// made once for the comparisons of one call (`Interp::repeated_block`).
pub(super) fn block_ordering(
    interp: &Interp,
    block: &crate::vm::RepeatedBlock<'_>,
    a: &Value,
    b: &Value,
) -> Result<std::cmp::Ordering, Flow> {
    let v = block.call(interp, smallvec::SmallVec::from([a.clone(), b.clone()]))?;
    Ok(int(interp, &v, "comparison result")?.cmp(&0))
}

pub(super) fn enum_extreme(interp: &Interp, recv: &Value, args: &Args, min: bool) -> EvalResult {
    if args.block.is_none() {
        if let Value::Array(a) = recv {
            match &**a {
                ArrayData::Ints(xs) if !xs.is_empty() => {
                    let best = if min {
                        xs.iter().min()
                    } else {
                        xs.iter().max()
                    };
                    return Ok(Value::Int(*best.unwrap()));
                }
                ArrayData::Floats(xs) if !xs.is_empty() => {
                    let pick = |a: &&f64, b: &&f64| crate::interp::float_order(**a, **b);
                    let best = if min {
                        xs.iter().min_by(pick)
                    } else {
                        xs.iter().max_by(pick)
                    };
                    return Ok(Value::Float(*best.unwrap()));
                }
                _ => {}
            }
        }
    }
    let items = collect(interp, recv)?;
    let mut best: Option<Value> = None;
    let rb = args.block.as_ref().map(|b| interp.repeated_block(b));
    for x in items {
        best = Some(match best {
            None => x,
            Some(b) => {
                let o = match &rb {
                    None => interp.compare(&x, &b)?,
                    Some(cmp) => block_ordering(interp, cmp, &x, &b)?,
                };
                if (min && o.is_lt()) || (!min && o.is_gt()) {
                    x
                } else {
                    b
                }
            }
        });
    }
    Ok(best.unwrap_or(Value::Nil))
}

// ----- Array::Builder -------------------------------------------------------------------

/// `Array::Builder#<<` and `#push`: the generic form of their twin
/// (`fast.rs`), which answers every call of a builder with one value;
/// the others come here: `push` with no value or several, and a receiver
/// of another kind, which raises.
pub(super) fn ab_push(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    ab(interp, recv)?
        .borrow_mut()
        .extend(args.pos.iter().cloned());
    Ok(recv.clone())
}

fn ab_new(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let items = match args.pos.first() {
        None => Vec::new(),
        Some(n) => {
            let n = int(interp, n, "size")?.max(0) as usize;
            super::sized(interp, &[n, std::mem::size_of::<Value>()])?;
            vec![args.arg(1).clone(); n]
        }
    };
    Ok(Value::ArrayBuilder(Value::array_builder(items)))
}

fn ab_set(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = ab(interp, recv)?;
    let idx = int(interp, args.arg(0), "index")?;
    let mut v = b.borrow_mut();
    let n = v.len() as i64;
    let idx = if idx < 0 { n + idx } else { idx };
    if idx < 0 {
        return Err(interp.err_index("index out of bounds"));
    }
    // At the end, it appends; past it, a gap would hold nils the
    // element type may not allow.
    let idx = idx as usize;
    if idx > v.len() {
        return Err(interp.err_index(&format!("index {idx} out of bounds (size {n})")));
    }
    if idx == v.len() {
        v.push(args.arg(1).clone());
    } else {
        v[idx] = args.arg(1).clone();
    }
    Ok(args.arg(1).clone())
}

// ----- Hash ------------------------------------------------------------------------------

fn hash_build(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let builder = Value::hash_builder(ValueMap::default());
    interp.call_block(
        &b,
        smallvec::SmallVec::from([Value::HashBuilder(builder.clone())]),
    )?;
    let map = std::mem::take(&mut *write(interp, &builder)?);
    Ok(Value::Hash(Rc::new(crate::value::HashData::from(map))))
}

fn hash_fetch(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let h = hash(interp, recv)?;
    if let Some(v) = h.get(args.arg(0)) {
        return Ok(v.clone());
    }
    match (&args.block, args.pos.get(1)) {
        (Some(b), _) => interp.call_block(b, smallvec::SmallVec::from([args.arg(0).clone()])),
        (None, Some(d)) => Ok(d.clone()),
        (None, None) => Err(interp.raise(
            interp.program.exc.key_error,
            &format!("key not found: {}", interp.inspect(args.arg(0))?),
        )),
    }
}

fn hash_merge(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let other = hash(interp, args.arg(0))?.clone();
    let other = other.as_map();
    let mut rc = hash(interp, recv)?.clone();
    let block = args.block.clone();
    let map = crate::value::unique_mut(&mut rc).values_mut();
    let rb = block.as_ref().map(|b| interp.repeated_block(b));
    for (k, v) in other.iter() {
        let merged = match (map.get(k), &rb) {
            (Some(existing), Some(rb)) => rb.call(
                interp,
                smallvec::SmallVec::from([k.clone(), existing.clone(), v.clone()]),
            )?,
            _ => v.clone(),
        };
        map.insert(k.clone(), merged);
    }
    Ok(Value::Hash(rc))
}

fn hash_update_key(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let key = args.arg(0).clone();
    let current = hash(interp, recv)?.get(&key).unwrap_or(Value::Nil);
    let new = interp.call_block(&b, smallvec::SmallVec::from([current]))?;
    hash_update(interp, recv, |h| {
        h.insert(key, new);
    })
}

fn hash_filter(interp: &Interp, recv: &Value, args: Args, keep: bool) -> EvalResult {
    let b = block(interp, &args)?;
    let mut out = ValueMap::default();
    let rb = interp.repeated_block(&b);
    for (k, v) in hash(interp, recv)?.as_map().iter() {
        if rb
            .call(interp, smallvec::SmallVec::from([k.clone(), v.clone()]))?
            .is_truthy()
            == keep
        {
            out.insert(k.clone(), v.clone());
        }
    }
    Ok(Value::Hash(Rc::new(crate::value::HashData::from(out))))
}

fn set_build(interp: &Interp, _: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let builder = Value::set_builder(ValueSet::default());
    interp.call_block(
        &b,
        smallvec::SmallVec::from([Value::SetBuilder(builder.clone())]),
    )?;
    let s = std::mem::take(&mut *write(interp, &builder)?);
    Ok(Value::Set(Rc::new(s)))
}

// ----- Range -------------------------------------------------------------------------------

pub fn range_to_vec(interp: &Interp, r: &RangeVal) -> Result<Vec<Value>, Flow> {
    match (&r.lo, &r.hi) {
        (Value::Int(lo), Value::Int(hi)) => {
            Ok(int_span(*lo, *hi, r.exclusive).map(Value::Int).collect())
        }
        (lo, hi) if lo.is_str() && hi.is_str() => {
            let mut steps = string_steps(r).expect("a string range");
            Ok(std::iter::from_fn(|| steps.next())
                .map(Value::string)
                .collect())
        }
        _ => match date_steps(interp, r) {
            Some(dates) => {
                let (mut v, last) = dates?;
                let mut out = Vec::new();
                while let Some(d) = v {
                    v = date_next(interp, &d, &last, r.exclusive)?;
                    out.push(d);
                }
                Ok(out)
            }
            None => Err(interp.err_type(NOT_ITERABLE)),
        },
    }
}

/// What a range that does not iterate says (`Range#each`, `#to_a`, an
/// enumerator's `next`): which ranges do.
pub(super) const NOT_ITERABLE: &str =
    "cannot iterate over this range: a range of Ints (its end may be left out), of Strings or of Dates (both ends given) iterates";

/// A range of two `Date`s (#884): its first date, if the range holds
/// any, and its end. It steps by `Date#succ` and compares by `Date#<=>`,
/// the prelude's own methods of that one class; `None` for a range of
/// anything else.
pub(super) fn date_steps(
    interp: &Interp,
    r: &RangeVal,
) -> Option<Result<(Option<Value>, Value), Flow>> {
    let date = interp.program.world.class_by_name("Date")?;
    let is_date = |v: &Value| matches!(v, Value::Object(o) if o.class == date);
    if !is_date(&r.lo) || !is_date(&r.hi) {
        return None;
    }
    Some(
        date_within(interp, &r.lo, &r.hi, r.exclusive)
            .map(|inside| (inside.then(|| r.lo.clone()), r.hi.clone())),
    )
}

/// Whether date `d` is within a range ending at `last`.
fn date_within(interp: &Interp, d: &Value, last: &Value, exclusive: bool) -> Result<bool, Flow> {
    let c = match interp.send_by_id(
        d,
        interp.std_method("Date#<=>"),
        smallvec::SmallVec::from([last.clone()]),
        None,
    )? {
        Value::Int(c) => c,
        _ => return Err(interp.err_type("Date#<=> gave no Int")),
    };
    Ok(if exclusive { c < 0 } else { c <= 0 })
}

/// The date after `d` in a range ending at `last`, if there is one.
pub(super) fn date_next(
    interp: &Interp,
    d: &Value,
    last: &Value,
    exclusive: bool,
) -> Result<Option<Value>, Flow> {
    // (The last date of all has no next: the range ends there.)
    if !exclusive
        && matches!(
            interp.send_by_id(
                d,
                interp.std_method("Date#<=>"),
                smallvec::SmallVec::from([last.clone()]),
                None
            )?,
            Value::Int(0)
        )
    {
        return Ok(None);
    }
    let next = interp.send_by_id(
        d,
        interp.std_method("Date#succ"),
        smallvec::SmallVec::from([]),
        None,
    )?;
    Ok(date_within(interp, &next, last, exclusive)?.then_some(next))
}

/// The integers from `lo` to `hi`, without `hi` when `exclusive`: an
/// inclusive end may be `Int::MAX`, one past which does not fit.
pub(super) fn int_span(lo: i64, hi: i64, exclusive: bool) -> std::ops::RangeInclusive<i64> {
    if exclusive {
        match hi.checked_sub(1) {
            Some(last) => lo..=last,
            // Nothing is below `Int::MIN`: an empty range.
            None => std::ops::RangeInclusive::new(1, 0),
        }
    } else {
        lo..=hi
    }
}

/// The strings of a `String` range, one at a time (it may have more than
/// fit in memory).
pub(super) fn string_steps(r: &RangeVal) -> Option<super::text::StringSteps> {
    let (lo, hi) = (r.lo.as_str()?, r.hi.as_str()?);
    Some(super::text::StringSteps::new(lo, hi, r.exclusive))
}

pub(super) fn range_each(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let r = range(interp, recv)?;
    match (&r.lo, &r.hi) {
        (Value::Int(lo), Value::Int(hi)) => {
            super::each_value(interp, int_span(*lo, *hi, r.exclusive).map(Value::Int), &b)?;
        }
        // Endless: up to the last `Int`, as `next` does.
        (Value::Int(lo), Value::Nil) => {
            super::each_value(interp, (*lo..=i64::MAX).map(Value::Int), &b)?;
        }
        (Value::Int(lo), Value::Float(f)) if f.is_infinite() && *f > 0.0 => {
            super::each_value(interp, (*lo..=i64::MAX).map(Value::Int), &b)?;
        }
        _ => {
            if let Some(mut steps) = string_steps(r) {
                let rb = interp.repeated_block(&b);
                while let Some(v) = steps.next() {
                    rb.call(interp, smallvec::SmallVec::from([Value::string(v)]))?;
                }
                return Ok(Value::Nil);
            }
            if let Some(dates) = date_steps(interp, r) {
                let (mut v, last) = dates?;
                let rb = interp.repeated_block(&b);
                while let Some(d) = v {
                    rb.call(interp, smallvec::SmallVec::from([d.clone()]))?;
                    v = date_next(interp, &d, &last, r.exclusive)?;
                }
                return Ok(Value::Nil);
            }
            let rb = interp.repeated_block(&b);
            for v in range_to_vec(interp, r)? {
                rb.call(interp, smallvec::SmallVec::from([v]))?;
            }
        }
    }
    Ok(Value::Nil)
}

pub(super) fn range_step(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let step = int(interp, args.arg(0), "step")?;
    if step <= 0 {
        return Err(interp.err_arg("step must be positive"));
    }
    let b = block(interp, &args)?;
    let r = range(interp, recv)?;
    // The last value it may reach, `None` for an endless range.
    let (lo, last) = match (&r.lo, &r.hi) {
        (Value::Int(lo), Value::Int(hi)) if r.exclusive => match hi.checked_sub(1) {
            Some(last) => (*lo, Some(last)),
            None => return Ok(Value::Nil),
        },
        (Value::Int(lo), Value::Int(hi)) => (*lo, Some(*hi)),
        (Value::Int(lo), Value::Nil) => (*lo, None),
        _ => return Err(interp.err_type("step needs an integer range")),
    };
    let mut i = lo;
    let rb = interp.repeated_block(&b);
    while last.is_none_or(|l| i <= l) {
        rb.call(interp, smallvec::SmallVec::from([Value::Int(i)]))?;
        match i.checked_add(step) {
            Some(n) => i = n,
            None => break,
        }
    }
    Ok(Value::Nil)
}

// ----- Enumerator ----------------------------------------------------------------------------

fn enumerator_each(interp: &Interp, recv: &Value, args: Args) -> EvalResult {
    let b = block(interp, &args)?;
    let Value::Enumerator(e) = recv else {
        // A subclass's: by its `next`.
        return super::steps::each_by_next(interp, recv, &b);
    };
    // (The method it was made from, by id: never another of the name,
    // #1333.)
    interp.send_by_id(&e.recv, e.source, e.args.clone().into(), Some(b))
}

fn enumerator_next(interp: &Interp, recv: &Value, _: Args) -> EvalResult {
    super::steps::next(interp, recv)
}

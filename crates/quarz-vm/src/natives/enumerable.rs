//! The second batch of collection natives: blockless enumerators, the
//! comparator forms of `sort`/`min`/`max`, and the Ruby methods on Array,
//! Hash, Set, Range and their builders that the first batch left out.

use crate::rc::Rc;

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::collections::{
    ab, arr, arr_data, block_ordering, hash, hash_update, hb, index_opt, range, range_to_vec, read,
    sb, set, set_update, update, write,
};
use super::numeric::enumerator;
use super::{block, collect, int, string};

pub fn register(m: &mut super::Registry<NativeFn>) {
    // Enumerable: enumerators for the blockless forms.
    native!(m, "Enumerable#to_enum", |i, r, _| {
        enumerator(i, r, "Enumerable#to_enum", vec![])
    });
    native!(m, "Enumerable#map", |i, r, _| enumerator(
        i,
        r,
        "Enumerable#map",
        vec![]
    ));
    native!(m, "Enumerable#each_with_index", |i, r, _| {
        enumerator(i, r, "Enumerable#each_with_index", vec![])
    });
    native!(
        m,
        "Enumerable#sort_pairs",
        super::collections::enum_sort_pairs
    );
    // Through `each`, one element at a time (an endless source's too).
    native!(m, "Enumerable#each_with_index_pairs", |i, r, a| {
        let b = block(i, &a)?;
        let k = std::cell::Cell::new(0i64);
        let pairs = i.native_block(move |i, args| {
            let x = args.into_iter().next().unwrap_or(Value::Nil);
            let n = k.replace(k.get() + 1);
            i.call_block(
                &b,
                smallvec::SmallVec::from([Value::array(vec![x, Value::Int(n)])]),
            )
        });
        i.send_requirement(
            r,
            i.req_each(),
            "each",
            smallvec::SmallVec::from([]),
            Some(pairs),
        )?;
        Ok(Value::Nil)
    });
    native!(m, "Enumerable#each_slice", |i, r, a| {
        if int(i, a.arg(0), "size")? <= 0 {
            return Err(i.err_arg("invalid size"));
        }
        enumerator(i, r, "Enumerable#each_slice", a.pos.to_vec())
    });
    native!(m, "Enumerable#each_cons", |i, r, a| {
        if int(i, a.arg(0), "size")? <= 0 {
            return Err(i.err_arg("invalid size"));
        }
        enumerator(i, r, "Enumerable#each_cons", a.pos.to_vec())
    });

    // Enumerator
    native!(m, "Enumerator#peek", |i, r, _| super::steps::peek(i, r));
    native!(m, "Enumerator#rewind", |i, r, _| super::steps::rewind(i, r));

    // Array
    native!(m, "Array#slice", |i, r, a| {
        let items = arr(i, r)?;
        Ok(Value::array(slice_of(&items, i, a.arg(0), a.arg(1))?))
    });
    native!(m, "Array#take", |i, r, a| {
        let n = int(i, a.arg(0), "count")?;
        if n < 0 {
            return Err(i.err_arg("attempt to take negative size"));
        }
        let data = arr_data(i, r)?;
        Ok(data.slice(0, (n as usize).min(data.len())))
    });
    native!(m, "Array#drop", |i, r, a| {
        let n = int(i, a.arg(0), "count")?;
        if n < 0 {
            return Err(i.err_arg("attempt to drop negative size"));
        }
        let data = arr_data(i, r)?;
        Ok(data.slice((n as usize).min(data.len()), data.len()))
    });
    native!(m, "Array#values_at", |i, r, a| {
        let data = arr_data(i, r)?;
        let n = data.len() as i64;
        let mut out = Vec::with_capacity(a.pos.len());
        for idx in &a.pos {
            let k = int(i, idx, "index")?;
            let k = if k < 0 { n + k } else { k };
            out.push(if (0..n).contains(&k) {
                data.get(k as usize).unwrap_or(Value::Nil)
            } else {
                Value::Nil
            });
        }
        Ok(Value::array(out))
    });
    native!(m, "Array#fill", |i, r, a| {
        let value = a.arg(0).clone();
        if a.pos.len() == 1 {
            return update(i, r, |v| v.iter_mut().for_each(|x| *x = value.clone()));
        }
        let size = arr(i, r)?.len();
        let (start, len) = fill_bounds(i, size, a.arg(1), a.arg(2))?;
        fill_within(i, start, len, size)?;
        update(i, r, |v| {
            if v.len() < start + len {
                v.resize(start + len, Value::Nil);
            }
            v[start..start + len]
                .iter_mut()
                .for_each(|x| *x = value.clone());
        })
    });
    native!(m, "Array#product", |i, r, a| {
        let other = arr(i, a.arg(0))?;
        let mut out = Vec::new();
        for x in arr(i, r)?.iter() {
            for y in other.iter() {
                out.push(Value::array(vec![x.clone(), y.clone()]));
            }
        }
        Ok(Value::array(out))
    });
    native!(m, "Array#combination", |i, r, a| {
        let n = int(i, a.arg(0), "size")?;
        let items = arr(i, r)?;
        let mut out = Vec::new();
        if n >= 0 && n as usize <= items.len() {
            let mut current = Vec::new();
            combinations(i, &items, n as usize, 0, &mut current, &mut out)?;
        }
        Ok(Value::array(out))
    });
    native!(m, "Array#permutation", |i, r, a| {
        let items = arr(i, r)?;
        let n = match a.pos.first() {
            Some(n) => int(i, n, "size")?,
            None => items.len() as i64,
        };
        let mut out = Vec::new();
        if n >= 0 && n as usize <= items.len() {
            let mut used = vec![false; items.len()];
            let mut current = Vec::new();
            permutations(i, &items, n as usize, &mut used, &mut current, &mut out)?;
        }
        Ok(Value::array(out))
    });
    native!(m, "Array#bsearch", |i, r, a| {
        let b = block(i, &a)?;
        let data = arr_data(i, r)?.clone();
        let (mut lo, mut hi) = (0usize, data.len());
        let rb = i.repeated_block(&b);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let x = data.get(mid).unwrap_or(Value::Nil);
            if rb.call(i, smallvec::SmallVec::from([x]))?.is_truthy() {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        Ok(data.get(lo).unwrap_or(Value::Nil))
    });

    // Array::Builder
    native!(m, "Array::Builder#[]", |i, r, a| {
        let b = ab(i, r)?;
        if let Value::Range(rg) = a.arg(0) {
            let items = b.borrow();
            let (start, len) = range_bounds(i, items.len(), rg)?;
            return Ok(Value::array(items[start..start + len].to_vec()));
        }
        let v = index_opt(&b.borrow(), int(i, a.arg(0), "index")?);
        if v.is_nil() && !b.borrow().iter().any(|x| x.is_nil()) {
            return Err(i.err_index("index out of range"));
        }
        Ok(v)
    });
    native!(m, "Array::Builder#first", |i, r, a| {
        let items = ab(i, r)?.borrow();
        match a.pos.first() {
            None => Ok(items.first().cloned().unwrap_or(Value::Nil)),
            Some(n) => {
                let n = super::collections::count(i, n)?;
                Ok(Value::array(items.iter().take(n).cloned().collect()))
            }
        }
    });
    native!(m, "Array::Builder#last", |i, r, a| {
        let items = ab(i, r)?.borrow();
        match a.pos.first() {
            None => Ok(items.last().cloned().unwrap_or(Value::Nil)),
            Some(n) => {
                let n = super::collections::count(i, n)?;
                let skip = items.len().saturating_sub(n);
                Ok(Value::array(items.iter().skip(skip).cloned().collect()))
            }
        }
    });
    native!(m, "Array::Builder#index", |i, r, a| {
        let items = ab(i, r)?.borrow().clone();
        Ok(
            super::collections::position_equal(i, items.into_iter(), a.arg(0))?
                .map(|p| Value::Int(p as i64))
                .unwrap_or(Value::Nil),
        )
    });
    native!(m, "Array::Builder#join", |i, r, a| {
        let items = ab(i, r)?.borrow().clone();
        let sep = match a.pos.first() {
            Some(s) => string(i, s, "separator")?,
            None => "",
        };
        let mut parts = Vec::with_capacity(items.len());
        for x in &items {
            parts.push(i.to_s(x)?.to_string());
        }
        Ok(Value::string(parts.join(sep)))
    });
    native!(m, "Array::Builder#sort!", |i, r, a| {
        let b = ab(i, r)?;
        let mut items = std::mem::take(&mut *b.borrow_mut());
        let result = match &a.block {
            // (`T <: Comparable[T]`, `extension Array::Builder`: through
            // the conformance's witness, `compare_with`, #560.)
            None => i.sort_compared(&mut items),
            Some(cmp) => {
                let rb = i.repeated_block(cmp);
                i.sort_values(&mut items, |x, y| block_ordering(i, &rb, x, y))
            }
        };
        *b.borrow_mut() = items;
        result?;
        Ok(r.clone())
    });
    native!(m, "Array::Builder#sort_by!", |i, r, a| {
        let bl = block(i, &a)?;
        let b = ab(i, r)?;
        let items = b.borrow().clone();
        let mut keyed = Vec::with_capacity(items.len());
        let rb = i.repeated_block(&bl);
        for x in items {
            keyed.push((rb.call(i, smallvec::SmallVec::from([x.clone()]))?, x));
        }
        // (Stops at the first error; any order taken: #924.)
        let mut indices: Vec<usize> = (0..keyed.len()).collect();
        crate::interp::sort_fallible(&mut indices, |&x, &y| i.compare(&keyed[x].0, &keyed[y].0))?;
        *b.borrow_mut() = indices.into_iter().map(|k| keyed[k].1.clone()).collect();
        Ok(r.clone())
    });
    native!(m, "Array::Builder#uniq!", |i, r, _| {
        let b = ab(i, r)?;
        // Hashed apart from the builder: an element's own `hash` may use it.
        let items: Vec<Value> = b.borrow().clone();
        let seen: ValueSet = items.into_iter().collect();
        crate::keys::check()?;
        *b.borrow_mut() = seen.into_iter().collect();
        Ok(r.clone())
    });
    native!(m, "Array::Builder#compact!", |i, r, _| {
        ab(i, r)?.borrow_mut().retain(|x| !x.is_nil());
        Ok(r.clone())
    });
    native!(m, "Array::Builder#shuffle!", |i, r, _| {
        let b = ab(i, r)?;
        let mut v = b.borrow_mut();
        for k in (1..v.len()).rev() {
            let j = (super::random::next_random() % (k as u64 + 1)) as usize;
            v.swap(k, j);
        }
        drop(v);
        Ok(r.clone())
    });
    native!(m, "Array::Builder#rotate!", |i, r, a| {
        let count = match a.pos.first() {
            Some(n) => int(i, n, "count")?,
            None => 1,
        };
        let b = ab(i, r)?;
        let mut v = b.borrow_mut();
        if !v.is_empty() {
            let n = v.len() as i64;
            let k = count.rem_euclid(n) as usize;
            v.rotate_left(k);
        }
        drop(v);
        Ok(r.clone())
    });
    native!(m, "Array::Builder#fill", |i, r, a| {
        let value = a.arg(0).clone();
        let b = ab(i, r)?;
        if a.pos.len() == 1 {
            b.borrow_mut().iter_mut().for_each(|x| *x = value.clone());
            return Ok(r.clone());
        }
        let len_now = b.borrow().len();
        let (start, len) = fill_bounds(i, len_now, a.arg(1), a.arg(2))?;
        fill_within(i, start, len, len_now)?;
        let mut v = b.borrow_mut();
        if v.len() < start + len {
            v.resize(start + len, Value::Nil);
        }
        v[start..start + len]
            .iter_mut()
            .for_each(|x| *x = value.clone());
        drop(v);
        Ok(r.clone())
    });
    native!(m, "Array::Builder#replace", |i, r, a| {
        let items = collect(i, a.arg(0))?;
        *ab(i, r)?.borrow_mut() = items;
        Ok(r.clone())
    });
    native!(m, "Array::Builder#slice!", |i, r, a| {
        let b = ab(i, r)?;
        let len_now = b.borrow().len();
        let (start, len) = fill_bounds(i, len_now, a.arg(0), a.arg(1))?;
        let mut v = b.borrow_mut();
        let end = (start + len).min(v.len());
        let start = start.min(v.len());
        let removed: Vec<Value> = v.drain(start..end).collect();
        drop(v);
        Ok(Value::array(removed))
    });
    native!(m, "Array::Builder#delete_if", |i, r, a| {
        builder_filter(i, r, a, false)
    });
    native!(m, "Array::Builder#keep_if", |i, r, a| {
        builder_filter(i, r, a, true)
    });

    // Hash
    native!(m, "Hash#include?", |i, r, a| {
        let h = hash(i, r)?;
        Ok(Value::Bool(has_pair(i, |k| h.get(k), a.arg(0))?))
    });
    native!(m, "Hash#has_value?", |i, r, a| {
        let map = hash(i, r)?.as_map();
        Ok(Value::Bool(super::collections::any_equal(
            i,
            map.values().cloned(),
            a.arg(0),
        )?))
    });
    native!(m, "Hash#values_at", |i, r, a| {
        let h = hash(i, r)?;
        Ok(Value::array(
            a.pos
                .iter()
                .map(|k| h.get(k).unwrap_or(Value::Nil))
                .collect(),
        ))
    });
    native!(m, "Hash#fetch_values", |i, r, a| {
        let h = hash(i, r)?;
        let mut out = Vec::with_capacity(a.pos.len());
        for k in &a.pos {
            match h.get(k) {
                Some(v) => out.push(v.clone()),
                None => {
                    return Err(i.raise(
                        i.program.exc.key_error,
                        &format!("key not found: {}", i.inspect(k)?),
                    ))
                }
            }
        }
        Ok(Value::array(out))
    });
    native!(m, "Hash#compact", |i, r, _| {
        hash_update(i, r, |h| h.retain(|_, v| !v.is_nil()))
    });
    native!(m, "Hash#except", |i, r, a| {
        hash_update(i, r, |h| {
            for k in &a.pos {
                h.shift_remove(k);
            }
        })
    });
    native!(m, "Hash#slice", |i, r, a| {
        let h = hash(i, r)?;
        let mut out = ValueMap::default();
        for k in &a.pos {
            if let Some(v) = h.get(k) {
                out.insert(k.clone(), v.clone());
            }
        }
        Ok(Value::Hash(Rc::new(crate::value::HashData::from(out))))
    });

    // Hash::Builder
    native!(m, "Hash::Builder#merge!", |i, r, a| {
        let other = hash(i, a.arg(0))?.clone();
        let other = other.as_map();
        let b = hb(i, r)?;
        // Key by key when a key's own `==` or `hash` may run: one that
        // raises is not put, the ones before it are (as Ruby's merge!).
        let custom = other.keys().any(crate::keys::is_custom);
        match &a.block {
            None if !custom => {
                write(i, b)?.extend(other.iter().map(|(k, v)| (k.clone(), v.clone())))
            }
            None => {
                for (k, v) in other.iter() {
                    super::collections::builder_put(i, b, k.clone(), v.clone())?;
                }
            }
            Some(bl) => {
                let rb = i.repeated_block(bl);
                for (k, v) in other.iter() {
                    let existing = read(i, b)?.get(k).cloned();
                    crate::keys::check()?;
                    let merged = match existing {
                        Some(old) => {
                            rb.call(i, smallvec::SmallVec::from([k.clone(), old, v.clone()]))?
                        }
                        None => v.clone(),
                    };
                    if crate::keys::is_custom(k) {
                        super::collections::builder_put(i, b, k.clone(), merged)?;
                    } else {
                        write(i, b)?.insert(k.clone(), merged);
                    }
                }
            }
        }
        Ok(r.clone())
    });
    native!(m, "Hash::Builder#update", |i, r, a| {
        let bl = block(i, &a)?;
        let b = hb(i, r)?;
        let key = a.arg(0).clone();
        let current = read(i, b)?.get(&key).cloned().unwrap_or(Value::Nil);
        crate::keys::check()?;
        let next = i.call_block(&bl, smallvec::SmallVec::from([current]))?;
        if crate::keys::is_custom(&key) {
            super::collections::builder_put(i, b, key, next)?;
        } else {
            write(i, b)?.insert(key, next);
        }
        Ok(r.clone())
    });
    native!(m, "Hash::Builder#each_pair", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for (k, v) in builder_pairs(i, r)? {
            rb.call(i, smallvec::SmallVec::from([k, v]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash::Builder#each_key", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for (k, _) in builder_pairs(i, r)? {
            rb.call(i, smallvec::SmallVec::from([k]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash::Builder#each_value", |i, r, a| {
        let b = block(i, &a)?;
        let rb = i.repeated_block(&b);
        for (_, v) in builder_pairs(i, r)? {
            rb.call(i, smallvec::SmallVec::from([v]))?;
        }
        Ok(Value::Nil)
    });
    native!(m, "Hash::Builder#fetch", |i, r, a| {
        let found = read(i, hb(i, r)?)?.get(a.arg(0)).cloned();
        match (found, &a.block) {
            (Some(v), _) => Ok(v),
            (None, Some(b)) => i.call_block(b, smallvec::SmallVec::from([a.arg(0).clone()])),
            (None, None) => Ok(a.arg(1).clone()),
        }
    });
    native!(m, "Hash::Builder#has_key?", |i, r, a| {
        Ok(Value::Bool(read(i, hb(i, r)?)?.contains_key(a.arg(0))))
    });
    native!(m, "Hash::Builder#include?", |i, r, a| {
        let h = read(i, hb(i, r)?)?;
        Ok(Value::Bool(has_pair(i, |k| h.get(k).cloned(), a.arg(0))?))
    });
    native!(m, "Hash::Builder#value?", |i, r, a| {
        let values: Vec<Value> = read(i, hb(i, r)?)?.values().cloned().collect();
        Ok(Value::Bool(super::collections::any_equal(
            i,
            values.into_iter(),
            a.arg(0),
        )?))
    });
    native!(m, "Hash::Builder#length", |i, r, _| {
        Ok(Value::Int(read(i, hb(i, r)?)?.len() as i64))
    });
    native!(m, "Hash::Builder#select!", |i, r, a| {
        hash_builder_filter(i, r, a, true)
    });
    native!(m, "Hash::Builder#keep_if", |i, r, a| {
        hash_builder_filter(i, r, a, true)
    });
    native!(m, "Hash::Builder#reject!", |i, r, a| {
        hash_builder_filter(i, r, a, false)
    });
    native!(m, "Hash::Builder#delete_if", |i, r, a| {
        hash_builder_filter(i, r, a, false)
    });
    native!(m, "Hash::Builder#transform_values!", |i, r, a| {
        let bl = block(i, &a)?;
        let b = hb(i, r)?;
        let mut out = ValueMap::default();
        let rb = i.repeated_block(&bl);
        for (k, v) in builder_pairs(i, r)? {
            out.insert(k, rb.call(i, smallvec::SmallVec::from([v]))?);
        }
        *write(i, b)? = out;
        Ok(r.clone())
    });
    native!(m, "Hash::Builder#compact!", |i, r, _| {
        write(i, hb(i, r)?)?.retain(|_, v| !v.is_nil());
        Ok(r.clone())
    });
    native!(m, "Hash::Builder#replace", |i, r, a| {
        let other = hash(i, a.arg(0))?.as_map().into_owned();
        *write(i, hb(i, r)?)? = other;
        Ok(r.clone())
    });

    // Set
    native!(m, "Set#proper_subset?", |i, r, a| {
        let other = set(i, a.arg(0))?;
        let mine = set(i, r)?;
        Ok(Value::Bool(
            mine.len() < other.len() && mine.iter().all(|x| other.contains(x)),
        ))
    });
    native!(m, "Set#proper_superset?", |i, r, a| {
        let other = set(i, a.arg(0))?;
        let mine = set(i, r)?;
        Ok(Value::Bool(
            mine.len() > other.len() && other.iter().all(|x| mine.contains(x)),
        ))
    });
    native!(m, "Set#disjoint?", |i, r, a| {
        let other = set(i, a.arg(0))?;
        Ok(Value::Bool(!set(i, r)?.iter().any(|x| other.contains(x))))
    });
    native!(m, "Set#intersect?", |i, r, a| {
        let other = set(i, a.arg(0))?;
        Ok(Value::Bool(set(i, r)?.iter().any(|x| other.contains(x))))
    });
    native!(m, "Set#merge", |i, r, a| {
        let items = collect(i, a.arg(0))?;
        set_update(i, r, |s| s.extend(items))
    });
    native!(m, "Set#add?", |i, r, a| {
        if set(i, r)?.contains(a.arg(0)) {
            return Ok(Value::Nil);
        }
        set_update(i, r, |s| {
            s.insert(a.arg(0).clone());
        })
    });
    native!(m, "Set#select", |i, r, a| set_filter(i, r, a, true));
    native!(m, "Set#reject", |i, r, a| set_filter(i, r, a, false));

    // Set::Builder
    native!(m, "Set::Builder#add?", |i, r, a| {
        if crate::keys::is_custom(a.arg(0)) {
            return Ok(Value::Bool(super::collections::set_builder_put(
                i,
                sb(i, r)?,
                a.arg(0).clone(),
            )?));
        }
        Ok(Value::Bool(write(i, sb(i, r)?)?.insert(a.arg(0).clone())))
    });
    native!(m, "Set::Builder#merge", |i, r, a| {
        let items = collect(i, a.arg(0))?;
        if items.iter().any(crate::keys::is_custom) {
            for x in items {
                super::collections::set_builder_put(i, sb(i, r)?, x)?;
            }
        } else {
            write(i, sb(i, r)?)?.extend(items);
        }
        Ok(r.clone())
    });
    native!(m, "Set::Builder#subtract", |i, r, a| {
        let items = collect(i, a.arg(0))?;
        let b = sb(i, r)?;
        for x in &items {
            if crate::keys::is_custom(x) {
                super::collections::set_builder_remove(i, b, x)?;
            } else {
                write(i, b)?.shift_remove(x);
            }
        }
        Ok(r.clone())
    });
    native!(m, "Set::Builder#clear", |i, r, _| {
        write(i, sb(i, r)?)?.clear();
        Ok(r.clone())
    });
    native!(m, "Set::Builder#replace", |i, r, a| {
        let items = collect(i, a.arg(0))?;
        *write(i, sb(i, r)?)? = items.into_iter().collect();
        Ok(r.clone())
    });
    native!(m, "Set::Builder#length", |i, r, _| {
        Ok(Value::Int(read(i, sb(i, r)?)?.len() as i64))
    });
    native!(m, "Set::Builder#select!", |i, r, a| {
        set_builder_filter(i, r, a, true)
    });
    native!(m, "Set::Builder#keep_if", |i, r, a| {
        set_builder_filter(i, r, a, true)
    });
    native!(m, "Set::Builder#reject!", |i, r, a| {
        set_builder_filter(i, r, a, false)
    });
    native!(m, "Set::Builder#delete_if", |i, r, a| {
        set_builder_filter(i, r, a, false)
    });

    // Range
    native!(m, "Range#empty?", |i, r, _| {
        let rg = range(i, r)?;
        Ok(Value::Bool(match (&rg.lo, &rg.hi) {
            (Value::Int(lo), Value::Int(hi)) => {
                if rg.exclusive {
                    lo >= hi
                } else {
                    lo > hi
                }
            }
            (_, Value::Nil) | (Value::Nil, _) => false,
            _ => match super::collections::string_steps(rg) {
                Some(mut steps) => steps.next().is_none(),
                None => range_to_vec(i, rg)?.is_empty(),
            },
        }))
    });
    native!(m, "Range#reverse_each", |i, r, a| {
        let b = block(i, &a)?;
        let rg = range(i, r)?;
        if let (Value::Int(lo), Value::Int(hi)) = (&rg.lo, &rg.hi) {
            // Counted down, not collected.
            let span = super::collections::int_span(*lo, *hi, rg.exclusive);
            super::each_value(i, span.rev().map(Value::Int), &b)?;
            return Ok(Value::Nil);
        }
        let rb = i.repeated_block(&b);
        for v in range_to_vec(i, rg)?.into_iter().rev() {
            rb.call(i, smallvec::SmallVec::from([v]))?;
        }
        Ok(Value::Nil)
    });
}

// ----- helpers ---------------------------------------------------------------------

/// A fill starts within the array or at its end: past it, the gap would
/// hold nils the element type may not allow. And it must fit in memory
/// (Ruby's "argument too big").
fn fill_within(interp: &Interp, start: usize, len: usize, size: usize) -> Result<(), Flow> {
    if start > size {
        return Err(interp.err_index(&format!("start {start} out of bounds (size {size})")));
    }
    let Some(end) = start.checked_add(len) else {
        return Err(interp.err_arg("argument too big"));
    };
    // Growing: whether the memory is there, before the fill takes it.
    if end > size {
        super::sized(interp, &[end, std::mem::size_of::<Value>()])?;
    }
    Ok(())
}

/// `start`/`length` arguments normalized to a slice of `len` elements
/// (a negative start counts from the end; the slice is clamped).
fn fill_bounds(
    interp: &Interp,
    len: usize,
    start: &Value,
    length: &Value,
) -> Result<(usize, usize), Flow> {
    let start = int(interp, start, "start")?;
    let count = int(interp, length, "length")?;
    let start = if start < 0 { len as i64 + start } else { start };
    if start < 0 {
        return Err(interp.err_index("start out of range"));
    }
    Ok((start as usize, count.max(0) as usize))
}

/// The elements `items[start, length]` (empty past the end).
fn slice_of(
    items: &[Value],
    interp: &Interp,
    start: &Value,
    length: &Value,
) -> Result<Vec<Value>, Flow> {
    let (start, len) = fill_bounds(interp, items.len(), start, length)?;
    if start > items.len() {
        return Ok(Vec::new());
    }
    let end = (start + len).min(items.len());
    Ok(items[start..end].to_vec())
}

/// The bounds a range selects from `len` elements.
fn range_bounds(interp: &Interp, len: usize, rg: &RangeVal) -> Result<(usize, usize), Flow> {
    let n = len as i64;
    let lo = match &rg.lo {
        Value::Nil => 0,
        v => int(interp, v, "range start")?,
    };
    let hi = match &rg.hi {
        Value::Nil => n,
        v => {
            let h = int(interp, v, "range end")?;
            let h = if h < 0 { n + h } else { h };
            if rg.exclusive {
                h
            } else {
                // Clamped to `len` below: `Int::MAX` fits after all.
                h.saturating_add(1)
            }
        }
    };
    let lo = if lo < 0 { n + lo } else { lo };
    let lo = lo.clamp(0, n);
    let hi = hi.clamp(lo, n);
    Ok((lo as usize, (hi - lo) as usize))
}

/// The `n`-element combinations of `items` from index `from`, extending
/// `current`, into `out`: one level of recursion per element chosen, so a
/// `SystemStackError` where `n` is too large for this stack (#923).
fn combinations(
    interp: &Interp,
    items: &[Value],
    n: usize,
    from: usize,
    current: &mut Vec<Value>,
    out: &mut Vec<Value>,
) -> Result<(), Flow> {
    if crate::sched::stack_exhausted() {
        return Err(interp.too_deep("enumerate"));
    }
    #[cfg(target_family = "wasm")]
    let Some(_depth) = crate::coro::Depth::enter() else {
        return Err(interp.too_deep("enumerate"));
    };
    if current.len() == n {
        out.push(Value::array(current.clone()));
        return Ok(());
    }
    for k in from..items.len() {
        current.push(items[k].clone());
        combinations(interp, items, n, k + 1, current, out)?;
        current.pop();
    }
    Ok(())
}

/// `combinations`' counterpart for the `n`-element permutations.
fn permutations(
    interp: &Interp,
    items: &[Value],
    n: usize,
    used: &mut [bool],
    current: &mut Vec<Value>,
    out: &mut Vec<Value>,
) -> Result<(), Flow> {
    if crate::sched::stack_exhausted() {
        return Err(interp.too_deep("enumerate"));
    }
    #[cfg(target_family = "wasm")]
    let Some(_depth) = crate::coro::Depth::enter() else {
        return Err(interp.too_deep("enumerate"));
    };
    if current.len() == n {
        out.push(Value::array(current.clone()));
        return Ok(());
    }
    for k in 0..items.len() {
        if used[k] {
            continue;
        }
        used[k] = true;
        current.push(items[k].clone());
        permutations(interp, items, n, used, current, out)?;
        current.pop();
        used[k] = false;
    }
    Ok(())
}

fn builder_filter(interp: &Interp, recv: &Value, args: Args, keep: bool) -> EvalResult {
    let bl = block(interp, &args)?;
    let b = ab(interp, recv)?;
    let items = b.borrow().clone();
    let mut out = Vec::new();
    let rb = interp.repeated_block(&bl);
    for x in items {
        if rb
            .call(interp, smallvec::SmallVec::from([x.clone()]))?
            .is_truthy()
            == keep
        {
            out.push(x);
        }
    }
    *b.borrow_mut() = out;
    Ok(recv.clone())
}

fn builder_pairs(interp: &Interp, recv: &Value) -> Result<Vec<(Value, Value)>, Flow> {
    Ok(read(interp, hb(interp, recv)?)?
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect())
}

fn hash_builder_filter(interp: &Interp, recv: &Value, args: Args, keep: bool) -> EvalResult {
    let bl = block(interp, &args)?;
    let b = hb(interp, recv)?;
    let mut out = ValueMap::default();
    let rb = interp.repeated_block(&bl);
    for (k, v) in builder_pairs(interp, recv)? {
        if rb
            .call(interp, smallvec::SmallVec::from([k.clone(), v.clone()]))?
            .is_truthy()
            == keep
        {
            out.insert(k, v);
        }
    }
    *write(interp, b)? = out;
    Ok(recv.clone())
}

fn set_filter(interp: &Interp, recv: &Value, args: Args, keep: bool) -> EvalResult {
    let bl = block(interp, &args)?;
    let mut out = ValueSet::default();
    let rb = interp.repeated_block(&bl);
    for x in set(interp, recv)?.iter() {
        if rb
            .call(interp, smallvec::SmallVec::from([x.clone()]))?
            .is_truthy()
            == keep
        {
            out.insert(x.clone());
        }
    }
    Ok(Value::Set(Rc::new(out)))
}

fn set_builder_filter(interp: &Interp, recv: &Value, args: Args, keep: bool) -> EvalResult {
    let bl = block(interp, &args)?;
    let b = sb(interp, recv)?;
    let items: Vec<Value> = read(interp, b)?.iter().cloned().collect();
    let mut out = ValueSet::default();
    let rb = interp.repeated_block(&bl);
    for x in items {
        if rb
            .call(interp, smallvec::SmallVec::from([x.clone()]))?
            .is_truthy()
            == keep
        {
            out.insert(x);
        }
    }
    *write(interp, b)? = out;
    Ok(recv.clone())
}

/// `Hash#include?` and `Hash::Builder#include?` (#622): whether `arg` is a
/// `[key, value]` pair of the hash, the answer `Enumerable#include?`'s
/// scan gives (a pair `==` to `arg`) by looking the key up: `arg` a
/// two-element array whose key is present and whose value is `==`
/// (`Interp::values_equal`, a user-defined `==` too) to the one stored.
fn has_pair(i: &Interp, get: impl Fn(&Value) -> Option<Value>, arg: &Value) -> Result<bool, Flow> {
    let Value::Array(a) = arg else {
        return Ok(false);
    };
    let items = a.values();
    let [k, v] = items.as_ref() else {
        return Ok(false);
    };
    match get(k) {
        Some(stored) => i.values_equal(&stored, v),
        None => Ok(false),
    }
}

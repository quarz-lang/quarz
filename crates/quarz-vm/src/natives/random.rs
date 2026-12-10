//! `Random`, and the `Kernel#rand`/`srand` family over the default
//! generator.

use crate::rc::Rc;
use std::cell::RefCell;

use crate::interp::{Args, EvalResult, Flow, Interp, NativeFn};
use crate::value::*;

use super::{float, int};

/// The generator behind `rand`/`srand` and `Random.rand`, one for the
/// whole program (whatever worker a task runs on; `Task.blocking`'s
/// helper threads use it too, so it is a real lock even with one worker).
static DEFAULT: std::sync::Mutex<Option<RandomState>> = std::sync::Mutex::new(None);

/// A seed from the platform's random source. wasm has no process id
/// (std's `process::id` panics there, #1705), and its address space is
/// the same at every start: std's hash keys come from WASI `random_get`,
/// drawn once per thread, and each `RandomState` adds one to them, so
/// each seed is a fresh SipHash of random keys.
#[cfg(target_family = "wasm")]
pub fn new_seed() -> i64 {
    use std::hash::BuildHasher;
    std::collections::hash_map::RandomState::new().hash_one(0u64) as i64
}

/// A seed from the clock and the address space.
#[cfg(not(target_family = "wasm"))]
pub fn new_seed() -> i64 {
    let t = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(1);
    let stack = &t as *const u64 as u64;
    (t ^ stack.rotate_left(32) ^ (std::process::id() as u64) << 48) as i64
}

fn with_default<R>(f: impl FnOnce(&mut RandomState) -> R) -> R {
    let mut d = crate::sched::lock(&DEFAULT);
    let state = d.get_or_insert_with(|| RandomState::new(new_seed()));
    f(state)
}

/// A random 64-bit word from the default generator (used by `shuffle`
/// and `sample`).
pub fn next_random() -> u64 {
    with_default(|s| s.next_u64())
}

pub fn register(m: &mut super::Registry<NativeFn>) {
    native!(m, "Random.new", |_, _, a| {
        let seed = match a.pos.first() {
            Some(Value::Int(i)) => *i,
            Some(Value::BigInt(b)) => {
                use num_traits::ToPrimitive;
                b.to_i64()
                    .unwrap_or_else(|| (b.bits() as i64).wrapping_mul(0x9E3779B9))
            }
            _ => new_seed(),
        };
        Ok(Value::Random(Rc::new(RefCell::new(RandomState::new(seed)))))
    });
    native!(m, "Random.new_seed", |_, _, _| Ok(Value::Int(new_seed())));
    native!(m, "Random.rand", |i, _, a| with_default(|s| draw(i, s, &a)));
    native!(m, "Random.bytes", |i, _, a| {
        let n = int(i, a.arg(0), "size")?.max(0) as usize;
        super::sized(i, &[n])?;
        Ok(Value::bytes(with_default(|s| random_bytes(s, n))))
    });
    native!(m, "Random#seed", |i, r, _| {
        Ok(Value::Int(rng(i, r)?.borrow().seed))
    });
    native!(m, "Random#rand", |i, r, a| {
        draw(i, &mut rng(i, r)?.borrow_mut(), &a)
    });
    native!(m, "Random#bytes", |i, r, a| {
        let n = int(i, a.arg(0), "size")?.max(0) as usize;
        super::sized(i, &[n])?;
        Ok(Value::bytes(random_bytes(&mut rng(i, r)?.borrow_mut(), n)))
    });
    native!(m, "Random#==", |i, r, a| {
        Ok(Value::Bool(match a.arg(0) {
            Value::Random(other) => Rc::ptr_eq(rng(i, r)?, other),
            _ => false,
        }))
    });
    native!(m, "Kernel#rand", |i, _, a| with_default(|s| draw(i, s, &a)));
    native!(m, "Kernel#srand", |i, _, a| {
        let seed = match a.pos.first() {
            Some(v) => int(i, v, "seed")?,
            None => new_seed(),
        };
        Ok(Value::Int(with_default(|s| {
            let previous = s.seed;
            *s = RandomState::new(seed);
            previous
        })))
    });
}

fn rng<'a>(interp: &Interp, v: &'a Value) -> Result<&'a Rc<RefCell<RandomState>>, Flow> {
    match v {
        Value::Random(r) => Ok(r),
        _ => Err(interp.err_type("expected a Random")),
    }
}

fn random_bytes(state: &mut RandomState, n: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let word = state.next_u64().to_le_bytes();
        let take = (n - out.len()).min(8);
        out.extend_from_slice(&word[..take]);
    }
    out
}

/// `rand`, `rand(max)`, `rand(max_float)`, `rand(range)`.
fn draw(interp: &Interp, state: &mut RandomState, args: &Args) -> EvalResult {
    match args.pos.first() {
        None => Ok(Value::Float(state.next_f64())),
        Some(Value::Int(n)) => {
            if *n <= 0 {
                return Err(interp.err_arg(&format!("invalid argument: {n}")));
            }
            Ok(Value::Int(state.below(*n as u64) as i64))
        }
        Some(Value::Float(f)) => {
            if *f <= 0.0 {
                return Err(interp.err_arg(&format!("invalid argument: {f}")));
            }
            Ok(Value::Float(state.next_f64() * f))
        }
        Some(Value::Range(r)) => match (&r.lo, &r.hi) {
            (Value::Int(lo), Value::Int(hi)) => {
                let hi = if r.exclusive {
                    hi.checked_sub(1)
                } else {
                    Some(*hi)
                };
                let Some(hi) = hi.filter(|hi| hi >= lo) else {
                    return Err(interp.err_arg("invalid argument: empty range"));
                };
                // In 64 bits unsigned: `Int::MIN..Int::MAX` spans them all.
                let span = hi.wrapping_sub(*lo) as u64;
                let k = match span.checked_add(1) {
                    Some(n) => state.below(n),
                    None => state.next_u64(),
                };
                Ok(Value::Int(lo.wrapping_add(k as i64)))
            }
            (lo, hi) => {
                let lo = float(interp, lo, "range start")?;
                let hi = float(interp, hi, "range end")?;
                if hi < lo {
                    return Err(interp.err_arg("invalid argument: empty range"));
                }
                Ok(Value::Float(lo + state.next_f64() * (hi - lo)))
            }
        },
        Some(other) => Err(interp.err_type(&format!(
            "rand takes an Int, Float or Range, got {}",
            interp.class_name(other)
        ))),
    }
}

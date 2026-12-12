//! The Quarz runtime that `quarz build --target wasm32-wasip1 --js`
//! links: quarz-vm with its `jspi` feature, which switches tasks through
//! JSPI rather than Asyncify (#1682). It adds no code: the staticlib
//! holds quarz-vm's, under a name of its own (see its `Cargo.toml`).

pub use quarz_vm;

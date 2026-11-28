#![no_std]
//! Forces monomorphisation of every kopis operation.
//!
//! The crate's whole API is const-generic, so a `libkopis.rlib` built on its own need not contain
//! every instantiation of the KEM code. `scan-instrs.py` builds this crate instead, for each
//! target and backend, and disassembles it along with kopis and its dependencies.
//!
//! Nothing here needs to run, or even to link. It only needs to exist in the object code.

/// One `extern "C"` entry point per parameter set, exercising keygen, encapsulation and
/// decapsulation so that every generic instance is codegen'd.
macro_rules! probe {
    ($f:ident, $m:ident) => {
        #[unsafe(no_mangle)]
        pub extern "C" fn $f(sk_bytes: &[u8; 32], randomness: &[u8; 32], out: &mut [u8; 32]) {
            use kopis::kem_traits::{Decapsulate, Decapsulator, KeyInit};
            use kopis::$m::DecapsulationKey;

            let sk = DecapsulationKey::new(&(*sk_bytes).into());
            let (ct, _) = sk.encapsulation_key().encapsulate_deterministic(randomness);
            let ss = sk.decapsulate(&ct);
            out.copy_from_slice(&ss);
        }
    };
}

probe!(probe512, kopis512);
probe!(probe768, kopis768);
probe!(probe1024, kopis1024);

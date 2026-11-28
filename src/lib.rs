#![no_std]
// `unsafe` is confined to `backend::avx2` / `backend::neon`, whichever the target compiles in;
// each opts back in explicitly. With no accelerated backend the crate contains none at all.
#![cfg_attr(not(any(kopis_avx2, kopis_neon)), forbid(unsafe_code))]
#![cfg_attr(any(kopis_avx2, kopis_neon), deny(unsafe_code))]
#![warn(
    clippy::unwrap_used,
    missing_docs,
    rust_2018_idioms,
    unused_lifetimes,
    unused_qualifications
)]
#![doc = include_str!("../README.md")]
// The Lean extraction build omits the `kem` trait impls, leaving the API they wrap without callers
#![cfg_attr(feature = "expose-private-types-to-lean", allow(dead_code))]

// The differential-test generator for the AVX2 intrinsics model writes a file; `std` is
// available to tests even though the crate itself is `no_std`.
#[cfg(test)]
extern crate std;

// Can't call it kem because we already have a kem module
pub use ::kem as kem_traits;

mod arithmetic;
mod backend;
mod consts;
mod impls;
mod kem;
mod pke;
mod sample;
mod ser;

pub use impls::*;

use turboshake::{
    CTurboShake256,
    digest::{ExtendableOutput, Update, XofReader},
};

/// Helper function that computes the 32-bytes digest of the concatenation of the given inputs
/// using TurboSHAKE256 with the given domain separator `DS`. Pass an empty slice for `input1` to
/// hash a single input.
// Note: we cannot take a `&[&[u8]]` because that's a nested borrow, which aeneas doesn't support
// yet.
pub(crate) fn turboshake256_hash<const DS: u8>(input0: &[u8], input1: &[u8]) -> [u8; 32] {
    let mut hasher = CTurboShake256::<DS>::default();
    hasher.update(input0);
    hasher.update(input1);

    let mut out = [0u8; 32];
    let mut reader = hasher.finalize_xof();
    reader.read(&mut out);

    out
}

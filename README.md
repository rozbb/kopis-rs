# kopis-rs

This crate is a pure-Rust, no-std implementation of the [Kopis](https://eprint.iacr.org/2026/2268) key encapsulation mechanism (KEM). Kopis is a lattice-based KEM that is designed to be secure against classical and quantum adversaries. Kopis has three security levels: Kopis-512, Kopis-768, and Kopis-1024. If you don't know what to use, just use Kopis-768.

# Features

The following feature flags are supported

* `getrandom` (default) — Enables `KopisXXX::generate_keypair()` and `EncapsulationKey::encapsulate()`, which take no arguments and use the OS random number generator.

For `no_std` environments, compile with `default-features = false`.

# Example code

Kopis implements the [`kem`](https://docs.rs/kem) traits, re-exported as `kopis::kem_traits`:

```rust
use kopis::{
    kem_traits::{Decapsulate, Encapsulate, Kem, KeyExport, KeyInit},
    kopis768::{EncapsulationKey, DecapsulationKey, Kopis768},
};

fn main() {
    // Alice generates a keypair
    let (dk, ek) = Kopis768::generate_keypair();

    // Alice serializes her decapsulation key (a 32-byte seed), and saves to disk
    let dk_bytes = dk.to_bytes();

    // Alice serializes her encapsulation key and sends to Bob, who deserializes it
    let ek_bytes = ek.to_bytes();
    let ek = EncapsulationKey::new(&ek_bytes);

    // Bob encapsulates to Alice and gets a shared secret ss1
    let (ct, ss1) = ek.encapsulate();

    // Alice receives the ciphertext. She reconstructs her decap key from her saved seed
    let dk_slice = dk_bytes.as_slice();
    // Cast the slice into a &kopis::kem_traits::common::array::Array
    let dk_arr = dk_slice.try_into().expect("dk_slice is 32B");
    let dk = DecapsulationKey::new(dk_arr);
    let ss2 = dk.decapsulate_slice(&ct).unwrap();

    // Check the shared secrets are equal
    assert_eq!(ss1, ss2);

    println!("KEM ran successfully");
}
```

# Backend selection

This crate supports three backends. By default, this crate will look at the target architecture, pick the right backend, and do CPU feature support testing at runtime as needed. The backends are:

* Serial — No special hardware necessary
* AVX2 — x86-64 CPUs with AVX2
* NEON — aarch64 CPUs with NEON and SHA3. Feature detection on aarch64 is OS-dependent, so it only works on Linux, Android, and Apple platforms. Elsewhere, NEON will only build if `+sha3` in the target features.

If you want to **force a specific backend** to be used, you can do so via CFG flags:
```sh
# portable only: no unsafe, no runtime dispatch
RUSTFLAGS='--cfg kopis_backend="serial"' cargo build

# AVX2 unconditionally, with no runtime check and no fallback; needs +avx2
RUSTFLAGS='--cfg kopis_backend="avx2" -C target-feature=+avx2' cargo build

# likewise NEON; needs +sha3, which aarch64-apple-darwin has by default
RUSTFLAGS='--cfg kopis_backend="neon"' cargo build
```

# Benchmarks

We have implemented benchmarks for key generation, encapsulation, and decapsulation for all variants. Simply run `./bench.sh auto` for autodetected backend, and `./bench.sh serial` for the serial (portable) backend.

# Formal verification

We formally verify that this Rust crate matches the Lean specification in [C2SP's `Kopis.lean`](https://github.com/C2SP/C2SP/blob/2b94c7c947c59a6fd8e96c58e0fa1a9ee346c351/kopis/Kopis.lean). Specifically, we check that the functions behind the public `kem` trait impls match the spec, for all supported backends. The trait impls themselves are thin wrappers, and are not extracted to Lean. We use [aeneas](https://github.com/AeneasVerif/aeneas) to lift the Rust implementation to Lean.

Read [`lean/README.md`](https://github.com/rozbb/kopis-rs/blob/main/lean/README.md) for more info on what is proved, what is not proved, and how to run proofs.

# Checking for constant-timeness

To ensure that we don't accidentally introduce timing side channels in the code, we perform two checks in `ct-check.sh`:

1. Run Valgrind with memory tainting to see if any functions branch on secrets. This is done in `ct-check/src/main.rs`. (macOS has no Valgrind implementation we can use, so this is skipped on Macs)
2. Compile the library and search the resulting binary for non-constant-time instructions. On x86, any instruction not on Intel's [DOIT list](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/resources/data-operand-independent-timing-instructions.html) (`ct-check/x86-doit.txt`) is reported, apart from a few exceptions in `ct-check/scan-instrs.py`. AArch64 is checked the same way against Arm's [DIT list](https://developer.arm.com/documentation/ddi0601/latest/AArch64-Registers/DIT--Data-Independent-Timing) (`ct-check/aarch64-dit.txt`). 32-bit Arm has no such list, so there the list of non-constant-time instructions is in `ct-check/scan-instrs.py`. The list of known false positives is in `ct-check/instr-allowlist.txt`.

Unlike ML-KEM, Kopis algorithms are constant time in _all_ inputs, not just the secret ones. So, in taint testing, when we test deserializing an encapsulation key, we taint the bytes. Similarly, we taint the randomness and public key bytes for `encapsulate`, and the secret key and ciphertext bytes in `decapsulate`.

We can only guarantee constant-timeness for optimized builds on CPUs whose multipliers are constant-time. For example, debug builds are NOT constant time (`subtle` has debug assertions), nor are builds for Cortex-M3 and below, since they have multipliers that early-exit.

Finally, technically, constant-timeness is only guaranteed if DOITM or PSTATE.DIT is enabled for x86 or AArch64, respectively. So if you really want to make sure that your instructions are constant-time, you need to enable those processor modes yourself.

# License

Licensed under either of

 * Apache License, Version 2.0, ([LICENSE-APACHE](https://github.com/rozbb/kopis-rs/blob/main/LICENSE-APACHE))
 * MIT license ([LICENSE-MIT](https://github.com/rozbb/kopis-rs/blob/main/LICENSE-MIT))

at your option.

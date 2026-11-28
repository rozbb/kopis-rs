# Kopis Formal Verification

This folder contains the machinery necessary to formally verify the `kopis-rs` crate against a Lean specification of Kopis.

## Building

This requires [elan](https://github.com/leanprover/elan), the Lean toolchain manager.

2. Run `make prove-kopis`. This proves the top-level theorems, showing that the Rust implementation matches the Lean implementation. These are in `TopLevelTheoremsSerial.lean`, `TopLevelTheoremsAvx2.lean`, and `TopLevelTheoremsNeon.lean`. The only one that matters is `TopLevelTheoremsSerial.lean`. The other two are copies of the first, with find-replace substitutions to point at other backends. This command will take a while. If you want to increase the number of threads (default is 8), then run `make prove-kopis LEAN_NUM_THREADS=16` or whatever you want.
3. Extra: Run `make test-avx2-model` and `make test-neon-model`. These run unit tests on the Lean formalizations of AVX2 and NEON SIMD instructions. aeneas doesn't know how to extract Rust SIMD intrinsics, so we had to axiomatize them.

### When Editing the Rust

If you edit the Rust, you will have to re-extract the Rust to Lean on all three backends. Do this by running `./extract_rust_to_lean.sh`. This outputs to `AeneasOutput/ExtractedRust{Serial,Avx2,Neon}.lean`

## What is Proved

We prove that the public-facing functions of this crate, in all backends, adhere to the official Kopis Lean [specification](https://github.com/C2SP/C2SP/blob/2b94c7c947c59a6fd8e96c58e0fa1a9ee346c351/kopis/Kopis.lean). We prove this assuming that aeneas correctly extracted our Rust, and assuming various axioms on `subtle`, `zeroize`, `turboshake`, and some Rust intrinsics that aeneas does not know how to extract. We also rely on aeneas axioms. In the next section we list where to find the axioms.

## Things that Humans Audit

Everything in `ForHumans/` is intended to be verified by humans. This includes:

* `AxiomCheck.lean` — Checks that no unexpected axioms are used
* `TurboSHAKE.lean` — Wychelean's TurboSHAKE, restated over the `BitVec 8` bytes the proofs use. The `turboshake` axioms below are stated in terms of these definitions.
* `TopLevelTheoremsSerial.lean` — States all the theorems necessary to fully constrain the KEM. This is stated in terms of the `serial` backend of Kopis. This file is automatically copied with string substitutions to apply to the AVX2 and NEON backends, generating `TopLevelTheoremsAvx2.lean` and `TopLevelTheoremsNeon.lean`, respectively.
* `Axioms/` — Contains all the axioms we need
  * `SubtleModel.lean` — Axioms for how the `subtle` crate behaves
  * `ZeroizeModel.lean` — Axioms for how the `zeroize` crate behaves
  * `TurboSHAKEModel.lean` — Axioms for how the `turboshake` crate behaves
  * `Avx2Intrinsics.lean` — Axioms for the intrinsics used in the AVX2 backend.
  * `NeonIntrinsics.lean` — Axioms for the intrinsics used in the NEON backend.

  Each backend's extraction has its own copy of the `subtle`, `zeroize`, and `turboshake` types, so the three crate models exist once per backend. They are stated against the serial backend, and, like the top-level theorems, copied with string substitutions to generate the `…Avx2.lean` and `…Neon.lean` files next to them.

  These files say how the crates' functions *behave*. The functions themselves (e.g., `turboshake.TurboShake.Insts.DigestUpdate.update`) are declared as opaque axioms by aeneas, in `AeneasOutput/`. The complete list of assumptions, from both places, is the audited list in `AxiomCheck.lean`.

The SIMD intrinsics are also unit-tested against known-answers. You can view how these known-answer tests are generated in `../src/backend/{avx2,neon}/intrinsics_vectors.rs`, and how they are run in `SpecTests/{Avx2,Neon}Intrinsics.lean`. You can regenerate the test vectors as follows:
```sh
# on an AVX2 x86-64 machine
KOPIS_REGEN_VECTORS=1 cargo test --lib intrinsics_vectors

# on an AArch64 machine with FEAT_SHA3 (any Apple silicon Mac)
RUSTFLAGS='-C target-feature=+sha3' KOPIS_REGEN_VECTORS=1 \
  cargo test --lib neon::intrinsics_vectors
```

Running `cargo test` on either arch will automatically check test vectors.

## Other Files

* `Kopis-<commit_id>` — A copy of the the official Kopis spec from [C2SP](https://github.com/C2SP/C2SP/blob/main/kopis), at commit `commit_id`.
* `Proofs/` — Contains all the proof files.
* `AeneasOutput/` — Contains all the Lean that aeneas extracted from the Rust.
* `AENEAS_VERSION.txt` — The aeneas release we use. It pins both the aeneas/charon binaries that `extract_rust_to_lean.sh` downloads and the aeneas Lean library in `lakefile.lean`, so the extraction and the library it is checked against always match. CI fails if `lake-manifest.json` pins a different aeneas.
* `scripts/` — Contains Python scripts that autogenerate some Lean files whose structure repeats across backends.

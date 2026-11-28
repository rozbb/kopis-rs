/-
  # Proofs/Avx2.lean — the AVX2 backend's aggregator.

  Importing this pulls in the AVX2 extraction, the assumed intrinsic semantics, the lane algebra
  they are composed with, the computable models the differential test evaluates, and the
  correspondence results for each vector routine.  `lake build KopisAvx2` builds exactly this
  closure.

  The generated twin proof stack (`Kopis.Avx2.Properties.*`) is a separate
  `lean_lib KopisAvx2Properties`; `TopLevelTheoremsAvx2` imports it.
-/
import ForHumans.Axioms.Avx2Intrinsics
import Proofs.Avx2.Lanes
import Proofs.Avx2.Model
import Proofs.Avx2.LaneArith
import Proofs.Avx2.NttReduce
import Proofs.Avx2.NttGrowth
import Proofs.Avx2.Tables
import Proofs.Avx2.NttAlgebra
import Proofs.Avx2.NttZeta
import Proofs.Avx2.NttValue
import Proofs.Avx2.NttWalk
import Proofs.Avx2.InvWalk
import Proofs.Avx2.Reduce
import Proofs.Avx2.Crt
import Proofs.Avx2.Transpose
import Proofs.Avx2.TransposeSpec
import Proofs.Avx2.NttMulLane
import Proofs.Avx2.SerLane
import Proofs.Avx2.SerPlan
import Proofs.Avx2.SerTail
import Proofs.Avx2.Ser
import Proofs.Avx2.SerGeneric
import Proofs.Avx2.SerEq
import Proofs.Avx2.SerDispatch
import Proofs.Avx2.Cbd
import Proofs.Avx2.CbdGeneric
import Proofs.Avx2.CbdEq
import Proofs.Avx2.CbdDispatch
import Proofs.Avx2.MulT

-- The four-way TurboSHAKE (`src/backend/avx2/keccak.rs`).  In progress: the spec-side bridge
-- from FIPS 202's bit-level state to the 64-bit word view the SIMD code computes on.
import Proofs.Avx2.Keccak.Bits
import Proofs.Avx2.Keccak.Round
import Proofs.Avx2.Keccak.Fused
import Proofs.Avx2.Keccak.State
import Proofs.Avx2.Keccak.Const
import Proofs.Avx2.Keccak.Ops
import Proofs.Avx2.Keccak.RoundSpec
import Proofs.Avx2.Keccak.Permute
import Proofs.Avx2.Keccak.Absorb
import Proofs.Avx2.Keccak.SpecState
import Proofs.Avx2.Keccak.KPBridge
import Proofs.Avx2.Keccak.Squeeze
import Proofs.Avx2.Keccak.Xof4
import Proofs.Avx2.Keccak.Conform
import Proofs.Avx2.SampleBridge
import Proofs.Avx2.SecretBridge

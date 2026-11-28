/-
  # Proofs/Avx2/Crt.lean — the CRT scheme, in the AVX2 namespace.

  Nothing here.  `Proofs/Crt/Scheme.lean` holds the whole of it, because the two-prime CRT
  transform is `src/arithmetic/ntt_crt.rs` and is shared by both vector backends — the file mentions no
  register width, no extracted constant and no instruction, which is exactly the test
  `Proofs/Bits/Lanes.lean` and `Proofs/Bits/Stream.lean` already pass.
  What is genuinely new on a second backend is the lane arrangement, not the mathematics.

  This file re-exports it under `Kopis.Avx2` so that no proof below `Proofs/Avx2/` changes.  The
  NEON stack has no such history to preserve and should `import Kopis.Crt.Scheme` directly.
-/
import Proofs.Crt.Scheme

namespace Kopis.Avx2

export Kopis.CrtScheme (q1 q2 crtQ crtQ_eq q1_pos q2_pos q1_q2_coprime garner_congr crt_unique
  exactness_bound_fits crt_endpoint garner_value crt_q1_inv_mont_ok garner_mult)

end Kopis.Avx2

/-
  # Proofs/Neon.lean — the NEON backend's aggregator.

  Importing this pulls in the NEON extraction, the assumed intrinsic semantics, the computable
  models the differential test evaluates, and the correspondence results for each vector routine.
  `lake build KopisNeon` builds exactly this closure.

  The generated twin proof stack (`Kopis.Neon.Properties.*`) is a separate
  `lean_lib KopisNeonProperties`, as the AVX2 one is; `TopLevelTheoremsNeon` imports it.
-/
import ForHumans.Axioms.NeonIntrinsics
import Proofs.Neon.Lanes
import Proofs.Neon.Model
import Proofs.Neon.SerLane
import Proofs.Neon.SerPlan
import Proofs.Neon.SerTail
import Proofs.Neon.Ser
import Proofs.Neon.SerGeneric
import Proofs.Neon.SerEq
import Proofs.Neon.SerDispatch
import Proofs.Neon.Cbd
import Proofs.Neon.CbdGeneric
import Proofs.Neon.CbdEq
import Proofs.Neon.CbdDispatch
import Proofs.Neon.LaneArith
import Proofs.Neon.Transpose
import Proofs.Neon.NttReduce
import Proofs.Neon.NttGrowth
import Proofs.Neon.Tables
import Proofs.Neon.Butterfly
import Proofs.Neon.Group
import Proofs.Neon.NttLevel
import Proofs.Neon.NttTransposed
import Proofs.Neon.NttBarrettIter
import Proofs.Neon.NttGroupLoop
import Proofs.Neon.InvNttLevel
import Proofs.Neon.NttZeta
import Proofs.Neon.NttValue
import Proofs.Neon.NttWalk
import Proofs.Neon.InvWalk
import Proofs.Neon.Reduce
import Proofs.Neon.MulT

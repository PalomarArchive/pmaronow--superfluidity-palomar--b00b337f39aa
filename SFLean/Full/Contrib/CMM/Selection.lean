module

public import SFLean.Full.Contrib.CMM.Container
public import SFLean.Full.Contrib.AMM.Selection

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CMM
open Thermal.Slab

theorem inRange_floor {s : SFLean.Full.Challenge.V2.Stiffness.SpatialData} {q : SUPC.Job}
    (hq : SUPC.InRange s 3 q) {D : ℝ} (hD : D ≤ SUPC.density q) : SUPC.InRange s D q :=
  ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hD, hq.2.2.2.2.2.2⟩

theorem application_valid (s : SFLean.Full.Challenge.V2.Stiffness.SpatialData)
    (hs : SUPC.GoodSpatialC s) (q : SUPC.Job) (hq : SUPC.InRange s 3 q)
    (k : KernelConstants) (hk : kernelConstantsValid k)
    (hsc : scaleRanges (SUPT.spatial s) (SUPC.native q)) (hf : k.floor q.t.val ≤ SUPC.density q)
    (hZ : PositivePartitionStatement (SUPC.native q)) (E : Event) (lam : ℝ) (hlam : 0 < lam)
    (A : Finset Site) (hA : A.Nonempty) (n : ℕ) :
    (Fix2.SAND.PathJob.mk (SUPT.spatial s) k (SUPC.native q) E A lam n).Valid :=
  ⟨hk, SUPC.native_basic s hs.1 q hq, ⟨hq.2.2.1, hq.2.2.2.1⟩, hsc, hf, hA,
    trivial, hlam, hZ⟩

end SFLean.Full.Contrib.CMM

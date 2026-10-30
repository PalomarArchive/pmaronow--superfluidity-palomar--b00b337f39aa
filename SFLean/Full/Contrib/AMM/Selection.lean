module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.W.AMM.Easy

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.AMM
open Thermal.Slab

def raiseFloor (k : KernelConstants) (D : ℝ) : KernelConstants :=
  { k with floor := fun t => max (k.floor t) D }

theorem raiseFloor_valid (k : KernelConstants) (D : ℝ) (hk : kernelConstantsValid k) :
    kernelConstantsValid (raiseFloor k D) := hk

theorem raiseFloor_marked (s : Spatial) (k : KernelConstants) (D : ℝ)
    (hk : MarkedKernelStatement s k) : MarkedKernelStatement s (raiseFloor k D) := by
  intro j hj
  obtain ⟨hq, ha, hs, hf, hA, hl, hlam⟩ := hj
  exact hk j ⟨hq, ha, hs, (le_max_left _ _).trans hf, hA, hl, hlam⟩

theorem inRange_floor {s : SFLean.Full.Challenge.V2.Stiffness.SpatialData} {q : SUPT.Job}
    (hq : SUPT.InRange s 3 q) {D : ℝ} (hD : D ≤ SUPT.density q) : SUPT.InRange s D q :=
  ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hD, hq.2.2.2.2.2.2⟩

theorem application_valid (s : SFLean.Full.Challenge.V2.Stiffness.SpatialData)
    (hs : SUPT.GoodSpatial s) (q : SUPT.Job) (hq : SUPT.InRange s 3 q)
    (k : KernelConstants) (hk : kernelConstantsValid k)
    (hsc : scaleRanges (SUPT.spatial s) (SUPT.native q)) (hf : k.floor q.t.val ≤ SUPT.density q)
    (hZ : PositivePartitionStatement (SUPT.native q)) (E : Event) (lam : ℝ) (hlam : 0 < lam)
    (A : Finset (Fin 3 → Fin q.K.val)) (hA : A.Nonempty) (n : ℕ) :
    (Application.mk s q k E lam A n).Valid :=
  ⟨hs, hq, hk, SUPT.native_basic s hs q hq, ⟨hq.2.2.1, hq.2.2.2.1⟩, hsc, hf,
    (SFLean.Full.W.AMM.sites_nonempty q A).mpr hA, SFLean.Full.W.AMM.sites_lattice q A, hlam, hZ⟩

end SFLean.Full.Contrib.AMM

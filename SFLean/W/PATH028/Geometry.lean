module

public import SFLean.Full.Winding.KernelNodes

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.PATH028
open SFLean.Full.Defs.Paths

theorem allowed_translate (N : ℕ) (L : Length) (a : ℝ) (v : R3)
    (X : Configuration N L) : translate N L v X ∈ allowed N L a ↔ X ∈ allowed N L a := by
  simp [allowed, torusDistance, translate, dist_add_right]

theorem continuous_translate (N : ℕ) (L : Length) (v : R3) :
    Continuous (translate N L v) := by
  unfold translate
  fun_prop

theorem isOpen_allowed (N : ℕ) (L : Length) (a : ℝ) : IsOpen (allowed N L a) := by
  simp only [allowed, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro h
  apply isOpen_lt continuous_const
  unfold torusDistance
  fun_prop

theorem isOpen_survives (N : ℕ) (L : Length) (a : ℝ) : IsOpen (survives N L a) := by
  simpa only [survives, MapsTo, mem_univ, true_implies] using
    ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ (isOpen_allowed N L a)

end SFLean.Full.W.PATH028

module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology Classical

namespace SFLean.Full.W.LNX033

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem interior_finite {U : Set R3} (hU : Bornology.IsBounded U) (depth : ℝ) :
    {v : Cell | SFLean.Full.NCRI.interior U depth v}.Finite := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  have hbox : {v : Cell | ∀ c, v c ∈ Icc ⌈-R⌉ ⌊R⌋}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  apply hbox.subset
  intro v hv c
  have hc := (PiLp.norm_apply_le (center v) c).trans (hR _ hv.1)
  change |(v c : ℝ)| ≤ R at hc
  exact ⟨Int.ceil_le.mpr (abs_le.mp hc).1, Int.le_floor.mpr (abs_le.mp hc).2⟩

theorem dilate_bounded {Ω : Set R3} (hΩ : Bornology.IsBounded Ω) (L : Length) :
    Bornology.IsBounded (dilate L Ω) := by
  have hc : Continuous (fun x : R3 => L.val • x) := by fun_prop
  exact (hΩ.isCompact_closure.image hc).isBounded.subset (Set.image_mono subset_closure)

theorem ActiveCellsStatement_holds : SFLean.Full.NCRI.Local.ActiveCellsStatement := by
  intro p hp v
  have hf := interior_finite (dilate_bounded hp.2.1 (side p)) 64
  simp only [active, dite_eq_left hf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

end SFLean.Full.W.LNX033

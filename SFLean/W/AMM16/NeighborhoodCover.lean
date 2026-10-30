module

public import SFLean.W.AMM16.Measure

@[expose] public section

noncomputable section
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM16
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem covered_set_mass (g : Geometry) (B : Finset Site) (S : Set R3)
    (hB : ∀ x ∈ S, ∃ v ∈ B, inCell g v x) :
    (positionLaw g 1) {X | X 0 ∈ S} ≤ (B.card : ℝ≥0∞) := by
  calc
    _ ≤ (positionLaw g 1) (⋃ v ∈ B, {X : Start 1 | inCell g v (X 0)}) :=
      measure_mono (by
        intro X hX
        obtain ⟨v, hv, hvX⟩ := hB (X 0) hX
        exact mem_iUnion₂.mpr ⟨v, hv, hvX⟩)
    _ ≤ ∑ v ∈ B, (positionLaw g 1) {X | inCell g v (X 0)} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ B, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun v _ => cell_mass_le_one g v)
    _ = _ := by simp

theorem NeighborhoodCoverSupplyStatement_holds :
    SFLean.Full.Contrib.AMM.NeighborhoodCoverSupplyStatement := by
  intro j hg _hl hA
  obtain ⟨B, hlattice, hcard, hcover⟩ :=
    finite_neighborhood_cover j.q.geometry hg j.A hA j.n
  refine ⟨B, hlattice, hcard, hcover, ?_⟩
  apply (covered_set_mass j.q.geometry B _ hcover).trans
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast hcard

end SFLean.Full.W.AMM16

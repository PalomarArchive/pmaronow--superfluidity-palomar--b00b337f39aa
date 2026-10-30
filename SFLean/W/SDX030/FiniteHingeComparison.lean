module

public import SFLean.Full.Thermal.Sandwich.Majorization

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX030

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Minimum-energy selections of each finite cardinality dominate shifted logarithmic sums. -/
theorem FiniteHingeComparisonStatement_holds (S : SandwichData H I) :
    SFLean.Full.Thermal.Sandwich.FiniteHingeComparisonStatement S := by
  classical
  intro hattain hvariational hS x _hx hlog h
  rw [hvariational (fun i => Real.log (x i)) h,
    hvariational (fun i => -S.time * S.tilted.energy i) h]
  refine iSup_le fun s => ?_
  let e : Fin s.card ↪ I :=
    s.equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨j, hj⟩ := hattain hS.2.2.1 s.card ⟨e⟩
  refine le_iSup_of_le (Finset.univ.map j) ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    (∑ i ∈ s, (Real.log (x i) - h)) =
        (∑ i ∈ s, Real.log (x i)) - (s.card : ℝ) * h := by
      simp [Finset.sum_sub_distrib]
    _ ≤ -S.time * lowestEnergySum S.tilted s.card - (s.card : ℝ) * h :=
      sub_le_sub_right (hlog s) _
    _ = ∑ i ∈ Finset.univ.map j, (-S.time * S.tilted.energy i - h) := by
      simp [Finset.sum_map, Finset.sum_sub_distrib, ← Finset.mul_sum, hj]

end SFLean.Full.W.SDX030

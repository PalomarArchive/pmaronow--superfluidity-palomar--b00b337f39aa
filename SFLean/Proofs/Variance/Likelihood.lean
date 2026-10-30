module

public import SFLean.Statements.Variance.Nodes

@[expose] public section

/-! Port of the complete Lemma 5.2(1) proof in L2 Probe 3, against explicit node dependencies. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- N2: completed likelihood and exact divergence. -/
theorem node_likelihood : NodeLikelihoodStatement := by
  intro h0a h0b X _ μ _ q hq hac
  letI : IsFiniteKernel q := (h0a.2 μ q hq).1
  letI : IsMarkovKernel (completion q) := h0a.1 q hq
  have hc : q ∘ₘ μ = μ.withDensity (inDensity q μ) :=
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  have hcm : Measurable (inDensity q μ) := Measure.measurable_rnDeriv _ _
  have h1m : Measurable (fun x => 1 - outMass q x) :=
    measurable_const.sub (q.measurable_coe MeasurableSet.univ)
  have hQ : completion q ∘ₘ μ = μ.withDensity (fun x => 1 - outMass q x + inDensity q μ x) := by
    rw [(h0a.2 μ q hq).2, hc, add_comm, ← withDensity_add_left h1m]
    rfl
  have hLm : Measurable (fun x => 1 - outMass q x + inDensity q μ x) := h1m.add hcm
  refine ⟨hQ ▸ withDensity_absolutelyContinuous _ _, ?_, ?_⟩
  · rw [hQ]
    exact Measure.rnDeriv_withDensity μ hLm
  · rw [h0b _ μ _ hLm hQ]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (q ∘ₘ μ) μ] with x hx
    have hq1 : outMass q x ≤ 1 := hq x
    have hx' : inDensity q μ x ≠ ∞ := hx.ne
    rw [ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top) hx',
      ENNReal.toReal_sub_of_le hq1 ENNReal.one_ne_top, ENNReal.toReal_one]
    congr 2
    ring

end SFLean.Variance

module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Marginal toolkit, ported from Probe 1. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

section Infra

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]

theorem lmarginal_congr_measure {μ ν : ∀ i, Measure (X i)} {s : Finset δ}
    (h : ∀ i ∈ s, μ i = ν i) (f : (∀ i, X i) → ℝ≥0∞) :
    lmarginal μ s f = lmarginal ν s f := by
  ext x
  simp only [lmarginal]
  have : (Measure.pi fun i : s => μ i) = Measure.pi fun i : s => ν i := by
    congr 1; funext i; exact h i i.2
  rw [this]

theorem lmarginal_mul_indep {μ : ∀ i, Measure (X i)} {s : Finset δ}
    {g f : (∀ i, X i) → ℝ≥0∞}
    (hg : ∀ x y : (∀ i, X i), (∀ i ∉ s, x i = y i) → g x = g y) (hf : Measurable f)
    (x : ∀ i, X i) :
    lmarginal μ s (fun z => g z * f z) x = g x * lmarginal μ s f x := by
  simp only [lmarginal]
  have hx : ∀ y : (∀ i : s, X i), g (updateFinset x s y) = g x := by
    intro y
    apply hg
    intro i hi
    simp [updateFinset, hi]
  simp_rw [hx]
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

theorem lmarginal_mono_on {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)] {s : Finset δ}
    {Pm : ∀ i, Set (X i)} (hnull : ∀ i ∈ s, μ i (Pm i)ᶜ = 0)
    {f g : (∀ i, X i) → ℝ≥0∞} (x : ∀ i, X i)
    (hfg : ∀ y : (∀ i, X i), (∀ i ∈ s, y i ∈ Pm i) → (∀ i ∉ s, y i = x i) → f y ≤ g y) :
    lmarginal μ s f x ≤ lmarginal μ s g x := by
  apply lintegral_mono_ae
  have hall : ∀ᵐ y ∂(Measure.pi fun i : s => μ i), ∀ i : s, y i ∈ Pm i := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ z ∂(μ i), z ∈ Pm i := by
      rw [ae_iff]
      simpa [Set.compl_def] using hnull i i.2
    exact (Measure.tendsto_eval_ae_ae (μ := fun j : s => μ j)).eventually hi
  filter_upwards [hall] with y hy
  apply hfg
  · intro i hi
    simpa [updateFinset, hi] using hy ⟨i, hi⟩
  · intro i hi
    simp [updateFinset, hi]

end Infra


/-- The three complete marginal lemmas of Probe 1, in the frozen node contract. -/
theorem node_b1 (I P : Type*) [DecidableEq I] [MeasurableSpace P] : NodeB1Statement I P := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν S h f
    exact lmarginal_congr_measure h f
  · intro μ S g f hg hf x
    exact lmarginal_mul_indep hg hf x
  · intro μ hμ S Pm hnull f g x hfg
    letI (i : I) : SigmaFinite (μ i) := hμ i
    exact lmarginal_mono_on hnull x hfg

end SFLean.Surgery

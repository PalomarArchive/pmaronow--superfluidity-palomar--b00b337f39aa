module

public import SFLean.Statements.Variance.Nodes

@[expose] public section

/-! Port of the complete fibre rectangle proof in L2 Probe 5. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Fibre concentration lets us move `1_A(y)` to `1_A(Φ x)` inside a fibre integral. -/
lemma fibre_indicator {μ : Measure X} {Φ : X → Y} (hΦ : Measurable Φ)
    {κ : Kernel Y X} (hκ_fib : ∀ᵐ y ∂(μ.map Φ), ∀ᵐ x ∂(κ y), Φ x = y)
    {A : Set Y} (hA : MeasurableSet A) (f : X → ℝ≥0∞) :
    ∀ᵐ y ∂(μ.map Φ), A.indicator (fun y => ∫⁻ x, f x ∂(κ y)) y =
      ∫⁻ x, (Φ ⁻¹' A).indicator f x ∂(κ y) := by
  filter_upwards [hκ_fib] with y hy
  by_cases hyA : y ∈ A
  · rw [Set.indicator_of_mem hyA]
    refine lintegral_congr_ae ?_
    filter_upwards [hy] with x hx
    rw [Set.indicator_of_mem (by simp [hx, hyA])]
  · rw [Set.indicator_of_notMem hyA]
    symm
    refine (lintegral_congr_ae ?_).trans (lintegral_zero)
    filter_upwards [hy] with x hx
    rw [Set.indicator_of_notMem (by simp [hx, hyA])]

lemma fibres_rectangle (μ : Measure X) [IsProbabilityMeasure μ] {Φ : X → Y} (hΦ : Measurable Φ)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ_fib : ∀ᵐ y ∂(μ.map Φ), ∀ᵐ x ∂(κ y), Φ x = y)
    (hκ_dis : κ ∘ₘ μ.map Φ = μ)
    (Q : Kernel X X) [IsMarkovKernel Q] (hQ : ∀ᵐ x ∂μ, ∀ᵐ x' ∂(Q x), Φ x' = Φ x)
    (L : X → ℝ≥0∞) (hLm : Measurable L) (hL : Q ∘ₘ μ = μ.withDensity L)
    {A : Set Y} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ y in A, (∫⁻ x in B, L x ∂(κ y)) ∂(μ.map Φ) =
      (μ.map Φ ⊗ₘ (Q ∘ₖ κ)) (A ×ˢ B) := by
  rw [Measure.compProd_apply_prod hA hB]
  -- left side: `∫_A ∫_B L dμ_y dμ_Φ = ∫ 1_{Φ⁻¹A ∩ B} L dμ = (μQ)(Φ⁻¹A ∩ B)`
  have hleft : ∫⁻ y in A, (∫⁻ x in B, L x ∂(κ y)) ∂(μ.map Φ) =
      (Q ∘ₘ μ) (Φ ⁻¹' A ∩ B) := by
    rw [hL, withDensity_apply _ ((hΦ hA).inter hB), ← lintegral_indicator hA]
    have h1 := fibre_indicator hΦ hκ_fib hA (B.indicator L)
    rw [lintegral_congr_ae (h1.mono fun y hy => by
      simp only [← lintegral_indicator hB] at hy ⊢; exact hy)]
    rw [← lintegral_indicator ((hΦ hA).inter hB)]
    conv_rhs => rw [← hκ_dis]
    rw [Measure.lintegral_bind κ.aemeasurable (by
      exact (hLm.indicator ((hΦ hA).inter hB)).aemeasurable)]
    refine lintegral_congr (fun y => lintegral_congr (fun x => ?_))
    simp only [Set.indicator, Set.mem_preimage, Set.mem_inter_iff]
    split_ifs <;> simp_all
  -- right side: `(μQ)(Φ⁻¹A ∩ B) = ∫ 1_A(Φ x) Q(x,B) dμ = ∫_A (μ_y Q)(B) dμ_Φ`
  have hright : (Q ∘ₘ μ) (Φ ⁻¹' A ∩ B) = ∫⁻ y in A, (Q ∘ₖ κ) y B ∂(μ.map Φ) := by
    rw [Measure.bind_apply ((hΦ hA).inter hB) Q.aemeasurable]
    have h2 : ∀ᵐ x ∂μ, Q x (Φ ⁻¹' A ∩ B) = (Φ ⁻¹' A).indicator (fun x => Q x B) x := by
      filter_upwards [hQ] with x hx
      by_cases hxA : Φ x ∈ A
      · rw [Set.indicator_of_mem (by exact hxA)]
        refine measure_congr ?_
        filter_upwards [hx] with x' hx'
        simp [hx', hxA]
      · rw [Set.indicator_of_notMem (by exact hxA)]
        refine measure_mono_null (fun x' hx' => ?_) (ae_iff.1 hx)
        simp only [Set.mem_inter_iff, Set.mem_preimage] at hx'
        simp only [Set.mem_setOf_eq]
        intro h; exact hxA (h ▸ hx'.1)
    rw [lintegral_congr_ae h2]
    simp_rw [Kernel.comp_apply' _ _ _ hB]
    rw [← lintegral_indicator hA]
    have h3 := fibre_indicator hΦ hκ_fib hA (fun x => Q x B)
    rw [lintegral_congr_ae h3]
    conv_lhs => rw [← hκ_dis]
    rw [Measure.lintegral_bind κ.aemeasurable
      (((Q.measurable_coe hB).indicator (hΦ hA))).aemeasurable]
  rw [hleft, hright]

/-- N7a: the complete rectangle identity, before countable-generation arguments. -/
theorem node_fiber_rectangle : NodeFiberRectangleStatement := by
  intro X Y _ _ μ _ Φ hΦ κ _ hκ Q _ hQ L hLm hL A B hA hB
  exact fibres_rectangle μ hΦ κ hκ.1 hκ.2 Q hQ L hLm hL hA hB

end SFLean.Variance

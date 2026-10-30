module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Gluing fibre densities

Source: Aronow–Lopatto, commit `edaf382`, `06-surgery.tex:630–638`,
Theorem 7.14 (`thm:surgery`), Step 7, the gluing converse of Lemma 5.4.
The global density is evaluated at `(Φ x, x)`, as in the frozen contract.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Concentration identifies a joint function with its diagonal pullback on each fibre. -/
lemma fiber_gluing_pullback_ae {μ : Measure X} {Φ : X → Y} {κ : Kernel Y X}
    (hκ : DisintegrationHolds μ Φ κ) (F : Y → X → ℝ≥0∞) :
    ∀ᵐ y ∂(μ.map Φ), (fun x => F (Φ x) x) =ᵐ[κ y] F y := by
  filter_upwards [hκ.1] with y hy
  filter_upwards [hy] with x hx
  rw [hx]

/-- Integrate a jointly measurable function by the concentrated fibre laws. -/
lemma fiber_gluing_lintegral (μ : Measure X) {Φ : X → Y} (hΦ : Measurable Φ)
    (κ : Kernel Y X) (hκ : DisintegrationHolds μ Φ κ)
    (F : Y → X → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (Φ x) x ∂μ) = ∫⁻ y, ∫⁻ x, F y x ∂(κ y) ∂(μ.map Φ) := by
  have hFm : Measurable (fun x => F (Φ x) x) :=
    hF.comp (hΦ.prodMk measurable_id)
  calc
    (∫⁻ x, F (Φ x) x ∂μ) =
        ∫⁻ y, ∫⁻ x, F (Φ x) x ∂(κ y) ∂(μ.map Φ) := by
      conv_lhs => rw [← hκ.2]
      exact Measure.lintegral_bind κ.aemeasurable hFm.aemeasurable
    _ = _ := lintegral_congr_ae ((fiber_gluing_pullback_ae hκ F).mono
      fun y hy => lintegral_congr_ae hy)

/-- The fibre density identities glue to the specified global density. -/
lemma fiber_gluing_withDensity (μ : Measure X) {Φ : X → Y} (hΦ : Measurable Φ)
    (κ : Kernel Y X) (hκ : DisintegrationHolds μ Φ κ)
    (Q : Kernel X X) (L : Y → X → ℝ≥0∞)
    (hLm : Measurable (Function.uncurry L))
    (hL : ∀ᵐ y ∂(μ.map Φ), Q ∘ₘ κ y = (κ y).withDensity (L y)) :
    Q ∘ₘ μ = μ.withDensity (fun x => L (Φ x) x) := by
  ext s hs
  calc
    (Q ∘ₘ μ) s = ∫⁻ y, (Q ∘ₘ κ y) s ∂(μ.map Φ) := by
      conv_lhs => rw [← hκ.2, Measure.bind_bind κ.aemeasurable Q.aemeasurable]
      exact Measure.bind_apply hs ((Measure.measurable_bind' Q.measurable).comp
        κ.measurable).aemeasurable
    _ = ∫⁻ y, ∫⁻ x in s, L y x ∂(κ y) ∂(μ.map Φ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hL] with y hy
      rw [hy, withDensity_apply _ hs]
    _ = ∫⁻ x in s, L (Φ x) x ∂μ := by
      have h := (fiber_gluing_lintegral μ hΦ κ hκ (fun y => s.indicator (L y))
        (hLm.indicator (measurable_snd hs))).symm
      calc
        _ = ∫⁻ x, s.indicator (L (Φ x)) x ∂μ := by
          simpa only [lintegral_indicator hs] using h
        _ = ∫⁻ x, s.indicator (fun z => L (Φ z) z) x ∂μ := by
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ s <;> simp [hx]
        _ = _ := lintegral_indicator hs _
    _ = (μ.withDensity (fun x => L (Φ x) x)) s :=
      (withDensity_apply _ hs).symm

/-- N9: joint fibre densities give global density, absolute continuity and divergence. -/
theorem node_fiber_gluing : NodeFiberGluingStatement := by
  intro hDensity X Y _ _ μ _ Φ hΦ κ _ hκ Q _ L hLm hL
  have hD := fiber_gluing_withDensity μ hΦ κ hκ Q L hLm hL
  have hGlobal : Measurable (fun x => L (Φ x) x) :=
    hLm.comp (hΦ.prodMk measurable_id)
  refine ⟨hD, ?_, ?_⟩
  · rw [hD]
    exact withDensity_absolutelyContinuous μ _
  · rw [hDensity (Q ∘ₘ μ) μ (fun x => L (Φ x) x) hGlobal hD]
    exact fiber_gluing_lintegral μ hΦ κ hκ
      (fun y x => ENNReal.ofReal (((L y x).toReal - 1) ^ 2))
      (((hLm.ennreal_toReal.sub measurable_const).pow_const 2).ennreal_ofReal)

end SFLean.Variance

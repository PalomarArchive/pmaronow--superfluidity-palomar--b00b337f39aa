module

public import SFLean.W.RESID02.KernelAction

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID02

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

theorem swapMiddle_preserving :
    MeasurePreserving (fun Q : (X × X) × X => ((Q.1.1, Q.2), Q.1.2))
      ((μ.prod μ).prod μ) ((μ.prod μ).prod μ) := by
  have ha := measurePreserving_prodAssoc μ μ μ
  have hb := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  exact ha.symm.comp (hb.comp ha)

theorem sandwich_triple_integrable {K : X × X → ℂ}
    (hK : Measurable K) (hK2 : MemLp K 2 (μ.prod μ))
    {w : X → ℂ} (hw : Measurable w) (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C)
    (u v : Lp ℂ 2 μ) :
    Integrable (fun Q : (X × X) × X =>
      star (u Q.1.1) * K (Q.1.1, Q.2) * w Q.2 * K (Q.2, Q.1.2) * v Q.1.2)
      ((μ.prod μ).prod μ) := by
  have ha := measurePreserving_prodAssoc μ μ μ
  have h₁ := memLp_tensor hK (Lp.stronglyMeasurable v).measurable hK2 (Lp.memLp v)
  have h₂ := (memLp_tensor (continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable)
    hK (Lp.memLp u).star hK2).comp_measurePreserving ha
  have hi : Integrable (fun R : (X × X) × X =>
      (K R.1 * v R.2) * (star (u R.1.1) * K (R.1.2, R.2)))
      ((μ.prod μ).prod μ) := memLp_one_iff_integrable.mp (h₁.mul h₂)
  have hw₁ : MemLp (fun R : (X × X) × X => w R.1.2) ∞ ((μ.prod μ).prod μ) :=
    memLp_top_of_bound ((hw.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable)
      C (Filter.Eventually.of_forall (fun R => hC R.1.2))
  have h := memLp_one_iff_integrable.mp
    ((hw₁.mul (memLp_one_iff_integrable.mpr hi)).comp_measurePreserving
      (swapMiddle_preserving (μ := μ)))
  convert h using 1
  funext Q
  dsimp only [Function.comp_apply, Pi.mul_apply]
  ring

variable [MeasureTheory.IsSeparable μ]

theorem kernel_sandwich_pair {K : X × X → ℂ}
    (hK : Measurable K) (hK2 : MemLp K 2 (μ.prod μ))
    (hstar : ∀ x y, star (K (x, y)) = K (y, x))
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hp : ∀ u v : Lp ℂ 2 μ,
      Integrable (fun Q : X × X => star (u Q.1) * K Q * v Q.2) (μ.prod μ) ∧
      inner ℂ u (B v) = ∫ Q : X × X, star (u Q.1) * K Q * v Q.2 ∂μ.prod μ)
    {w : X → ℂ} (hw : Measurable w) (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C)
    (u v : Lp ℂ 2 μ) :
    (∫ Q : X × X, star (u Q.1) *
      (∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂μ) * v Q.2 ∂μ.prod μ) =
      ∫ z, star (B u z) * w z * B v z ∂μ := by
  have hi := sandwich_triple_integrable hK hK2 hw C hC u v
  calc
    _ = ∫ Q : X × X, ∫ z,
        star (u Q.1) * K (Q.1, z) * w z * K (z, Q.2) * v Q.2 ∂μ ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun Q => by
        dsimp only
        rw [← integral_const_mul, ← integral_mul_const]
        congr 1
        funext z
        ring)
    _ = ∫ z, ∫ Q : X × X,
        star (u Q.1) * K (Q.1, z) * w z * K (z, Q.2) * v Q.2 ∂μ.prod μ ∂μ :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [kernel_action hK hK2 B hp u, kernel_action hK hK2 B hp v] with z huz hvz
      have hleft : (∫ x, star (u x) * K (x, z) ∂μ) = star (B u z) := by
        have hc : star (∫ y, K (z, y) * u y ∂μ) = ∫ y, star (K (z, y) * u y) ∂μ := by
          simpa only [starRingEnd_apply] using
            (integral_conj (f := fun y => K (z, y) * u y) (μ := μ)).symm
        rw [huz, hc]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by dsimp only; rw [star_mul, hstar])
      calc
        _ = (∫ x, star (u x) * K (x, z) ∂μ) *
            (w z * ∫ y, K (z, y) * v y ∂μ) := by
          rw [← integral_const_mul, ← integral_prod_mul
            (fun x => star (u x) * K (x, z)) (fun y => w z * (K (z, y) * v y))]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun Q => by ring)
        _ = _ := by rw [hleft, ← hvz]; ring

omit [MeasureTheory.IsSeparable μ] in
set_option maxHeartbeats 800000 in
theorem kernel_composition_measurable {K : X × X → ℂ} (hK : Measurable K)
    {w : X → ℂ} (hw : Measurable w) :
    Measurable (fun Q : X × X => ∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂μ) := by
  have h₁ : Measurable (fun R : (X × X) × X => K (R.1.1, R.2)) :=
    hK.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun R : (X × X) × X => w R.2) := hw.comp measurable_snd
  have h₃ : Measurable (fun R : (X × X) × X => K (R.2, R.1.2)) :=
    hK.comp (measurable_snd.prodMk measurable_fst.snd)
  exact ((h₁.mul h₂).mul h₃).stronglyMeasurable.integral_prod_right' (ν := μ) |>.measurable

end SFLean.Full.W.RESID02

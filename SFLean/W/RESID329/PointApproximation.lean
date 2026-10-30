module

public import SFLean.Full.Contrib.RESID329.PointApproximation
public import SFLean.W.RESID329.Regularization
public import SFLean.W.RESID329.ZeroLevel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.ACAL40

theorem pointMollified_fderiv_tendsto {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂euclideanLaw, Tendsto (fun n => fderiv ℝ (pointMollified K f n) x)
      atTop (𝓝 (fderiv ℝ f x)) := by
  let : euclideanLaw.IsAddHaarMeasure := by
    unfold euclideanLaw realLaw
    infer_instance
  exact mollified_fderiv_tendsto euclideanLaw hf (φ := pointBump K)
    (pointRadius_tendsto K) (fun n => by dsimp [pointBump]; linarith)

theorem supportedApproximation_fderiv {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) (x : Point) :
    fderiv ℝ (supportedApproximation K f n) x =
      (fderiv ℝ (shrink (mollifierRadius n)) (pointMollified K f n x)).comp
        (fderiv ℝ (pointMollified K f n) x) :=
  fderiv_comp x ((shrink_smooth _).differentiable (by simp) _)
    ((pointMollified_smooth hf n).differentiable (by simp) x)

theorem supportedApproximation_fderiv_tendsto {K : NNReal} {f : Point → ℝ}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂euclideanLaw,
      Tendsto (fun n => fderiv ℝ (supportedApproximation K f n) x)
        atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨R, hR⟩ := removedProfile_lipschitz
  filter_upwards [pointMollified_fderiv_tendsto hf, ae_fderiv_zero_on_zero hf] with x hx hz
  by_cases hx0 : f x = 0
  · rw [hz hx0] at hx ⊢
    have hbound (n : ℕ) : ‖fderiv ℝ (supportedApproximation K f n) x‖ ≤
        ((1 + R : NNReal) : ℝ) * ‖fderiv ℝ (pointMollified K f n) x‖ := by
      rw [supportedApproximation_fderiv hf]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact norm_fderiv_le_of_lipschitz ℝ (shrink_lipschitz hR (mollifierRadius_pos _))
    apply squeeze_zero_norm hbound
    simpa only [norm_zero, mul_zero] using hx.norm.const_mul (((1 + R : NNReal) : ℝ))
  · have hlim : Tendsto (fun n => |pointMollified K f n x| - 2 * mollifierRadius n)
        atTop (𝓝 |f x|) := by
      simpa only [Function.comp_def, mul_zero, sub_zero] using
        ((continuous_abs.tendsto _).comp (pointMollified_tendsto hf x)).sub
          (mollifierRadius_tendsto.const_mul 2)
    have hlt : ∀ᶠ n in atTop,
        2 * mollifierRadius n < |pointMollified K f n x| :=
      ((tendsto_order.mp hlim).1 0 (abs_pos.mpr hx0)).mono fun _ hn => sub_pos.mp hn
    apply hx.congr'
    filter_upwards [hlt] with n hn
    rw [supportedApproximation_fderiv hf, shrink_fderiv_id (mollifierRadius_pos n) hn]
    rfl

theorem PointSupportApproximationStatement_holds :
    SFLean.Full.Contrib.RESID329.PointSupportApproximationStatement := by
  intro g f hLip hb hp
  obtain ⟨K, hK⟩ := hLip
  obtain ⟨R, hR⟩ := removedProfile_lipschitz
  refine ⟨supportedApproximation K f, (1 + R) * K, ?_,
    supportedApproximation_tendsto hK, supportedApproximation_fderiv_tendsto hK⟩
  intro n
  exact ⟨supportedApproximation_smooth hK n, supportedApproximation_periodic hp n,
    supportedApproximation_support hK n, supportedApproximation_bound hK hb n,
    supportedApproximation_lipschitz hK hR n⟩

end SFLean.Full.W.RESID329

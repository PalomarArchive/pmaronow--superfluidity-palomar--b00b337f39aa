module

public import SFLean.W.RESID218.Euclidean

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID218
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.AFD09

attribute [local irreducible] euclideanField torusField

theorem torus_cut (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hW : boundedField (.torus L) W)
    (F : Start N → ℝ≥0∞) (hF : Measurable F)
    (hperiod : ∀ Y k, F (liftedEndpoint N L Y k) = F Y) (X Z : Start N) :
    (∫⁻ x, F (x (prefixTime s t oneTime)) * bridgeWeight N L r (addDuration s t) W x
      ∂freeBridge (.torus L) N (s.val + t.val) X Z) =
    ∫⁻ Y, F Y * torusField N L r s W X Y * torusField N L r t W Y Z
      ∂startLaw N L := by
  have hd : duration (s.val + t.val) = addDuration s t := by
    apply Subtype.ext
    simp [duration, addDuration, add_pos s.property t.property]
  have he (k : Sector N) : Measurable (fun Y =>
      F Y * euclideanField N L r s W X Y *
        euclideanField N L r t W Y (liftedEndpoint N L Z k)) :=
    (hF.mul (measurable_euclideanField N L r s W hW.1 hW.2.1).of_uncurry_left).mul
      (measurable_euclideanField N L r t W hW.1 hW.2.1).of_uncurry_right
  have hG : Measurable (fun Y => F Y * euclideanField N L r s W X Y *
      torusField N L r t W Y Z) :=
    (hF.mul (measurable_euclideanField N L r s W hW.1 hW.2.1).of_uncurry_left).mul
      (measurable_torusField N L r t W hW.1 hW.2.1).of_uncurry_right
  calc
    _ = ∑' k : Sector N, ∫⁻ Y,
        F Y * euclideanField N L r s W X Y *
          euclideanField N L r t W Y (liftedEndpoint N L Z k)
        ∂configurationLebesgue N := by
      rw [freeBridge, hd, lintegral_sum_measure]
      exact tsum_congr fun k => euclidean_cut N L r s t W hW.1 hW.2.1 F hF X _
    _ = ∫⁻ Y, ∑' k : Sector N, F Y * euclideanField N L r s W X Y *
        euclideanField N L r t W Y (liftedEndpoint N L Z k) ∂configurationLebesgue N :=
      (lintegral_tsum fun k => (he k).aemeasurable).symm
    _ = ∫⁻ Y, F Y * euclideanField N L r s W X Y * torusField N L r t W Y Z
        ∂configurationLebesgue N := by
      simp only [torusField, ENNReal.tsum_mul_left]
    _ = ∑' k : Sector N, ∫⁻ Y,
        F (liftedEndpoint N L Y k) * euclideanField N L r s W X (liftedEndpoint N L Y k) *
          torusField N L r t W (liftedEndpoint N L Y k) Z ∂startLaw N L :=
      SFLean.Full.W.PATH012.lintegral_configuration_tiling N L _ hG
    _ = ∫⁻ Y, ∑' k : Sector N, F Y *
        euclideanField N L r s W X (liftedEndpoint N L Y k) * torusField N L r t W Y Z
        ∂startLaw N L := by
      simp_rw [hperiod, torusField_shift_left N L r t W hW.1 hW.2.1 hW.2.2]
      rw [lintegral_tsum]
      intro k
      have h₁ : Measurable (fun Y : Start N =>
          euclideanField N L r s W X (liftedEndpoint N L Y k)) := by
        exact (measurable_euclideanField N L r s W hW.1 hW.2.1).comp
          (f := fun Y : Start N => (X, liftedEndpoint N L Y k))
          (by unfold liftedEndpoint; fun_prop)
      have h₂ : Measurable (fun Y : Start N => torusField N L r t W Y Z) :=
        (measurable_torusField N L r t W hW.1 hW.2.1).of_uncurry_right
      exact ((hF.mul h₁).mul h₂).aemeasurable
    _ = _ := by simp only [torusField, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

end SFLean.Full.W.RESID218

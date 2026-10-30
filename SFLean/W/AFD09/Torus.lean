module

public import SFLean.W.AFD09.Euclidean

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def torusField (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (X Y : Start N) : ℝ≥0∞ :=
  ∑' k : Sector N, euclideanField N L r u W X (liftedEndpoint N L Y k)

attribute [local irreducible] euclideanField torusField

theorem liftedEndpoint_add (N : ℕ) (L : Length) (X : Start N) (k l : Sector N) :
    liftedEndpoint N L (liftedEndpoint N L X k) l = liftedEndpoint N L X (k+l) := by
  ext i c
  change X i c+L.val*(k i c : ℝ)+L.val*(l i c : ℝ) = X i c+L.val*((k+l) i c : ℝ)
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem liftedEndpoint_zero (N : ℕ) (L : Length) (X : Start N) :
    liftedEndpoint N L X 0 = X := by
  ext i c
  simp [liftedEndpoint, integerVector]

theorem torusField_eq (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (X Y : Start N) :
    torusField N L r u W X Y = fieldKernel (.torus L) N r u.val W X Y := by
  have hd : duration u.val = u := by
    apply Subtype.ext
    simp [duration, u.property]
  rw [fieldKernel, ← lintegral_indicator
    (SFLean.Full.W.F2SAN006.survival_open (.torus L) N r isOpen_univ).measurableSet,
    freeBridge, hd, lintegral_sum_measure]
  unfold torusField euclideanField bridgeWeight
  rfl

theorem measurable_torusField (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun p : Start N × Start N => torusField N L r u W p.1 p.2) := by
  unfold torusField
  apply Measurable.tsum
  intro k
  exact (measurable_euclideanField N L r u W hm hW).comp
    (show Measurable (fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) by
      unfold liftedEndpoint
      fun_prop)

theorem torusField_shift_left (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (X Y : Start N) (l : Sector N) :
    torusField N L r u W (liftedEndpoint N L X l) Y = torusField N L r u W X Y := by
  unfold torusField
  rw [← (Equiv.addRight l).tsum_eq
    (fun k => euclideanField N L r u W (liftedEndpoint N L X l) (liftedEndpoint N L Y k))]
  apply tsum_congr
  intro k
  change euclideanField N L r u W (liftedEndpoint N L X l) (liftedEndpoint N L Y (k+l)) = _
  rw [← liftedEndpoint_add]
  exact euclideanField_shift N L r u W hm hW hp X (liftedEndpoint N L Y k) l

theorem torusField_reverse (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (X Y : Start N) : torusField N L r u W X Y = torusField N L r u W Y X := by
  unfold torusField
  rw [← (Equiv.neg (Sector N)).tsum_eq
    (fun k => euclideanField N L r u W Y (liftedEndpoint N L X k))]
  apply tsum_congr
  intro k
  have hs := euclideanField_shift N L r u W hm hW hp Y (liftedEndpoint N L X (-k)) k
  rw [liftedEndpoint_add, neg_add_cancel, liftedEndpoint_zero] at hs
  exact (euclideanField_reverse N L r u W hm hW X (liftedEndpoint N L Y k)).trans hs

theorem torusField_permute (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    torusField N L r u W (fun i => X (π i)) (fun i => Y (π i)) =
      torusField N L r u W X Y := by
  unfold torusField
  rw [← (SFLean.Full.W.PATH011.permuteSectors N π).tsum_eq
    (fun k => euclideanField N L r u W (fun i => X (π i))
      (liftedEndpoint N L (fun i => Y (π i)) k))]
  apply tsum_congr
  intro k
  exact euclideanField_permute N L r u W hm hW X (liftedEndpoint N L Y k) π

theorem torusField_split (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (X Z : Start N) :
    torusField N L r (addDuration s t) W X Z =
      ∫⁻ Y, torusField N L r s W X Y * torusField N L r t W Y Z ∂startLaw N L := by
  have he (k : Sector N) : Measurable (fun Y =>
      euclideanField N L r s W X Y * euclideanField N L r t W Y (liftedEndpoint N L Z k)) :=
    (measurable_euclideanField N L r s W hm hW).of_uncurry_left.mul
      (measurable_euclideanField N L r t W hm hW).of_uncurry_right
  have hF : Measurable (fun Y => euclideanField N L r s W X Y * torusField N L r t W Y Z) :=
    (measurable_euclideanField N L r s W hm hW).of_uncurry_left.mul
      (measurable_torusField N L r t W hm hW).of_uncurry_right
  calc
    _ = ∑' k : Sector N, ∫⁻ Y,
        euclideanField N L r s W X Y * euclideanField N L r t W Y (liftedEndpoint N L Z k)
          ∂configurationLebesgue N := by
      unfold torusField
      exact tsum_congr fun k => euclideanField_split N L r s t W hm hW X _
    _ = ∫⁻ Y, ∑' k : Sector N, euclideanField N L r s W X Y *
        euclideanField N L r t W Y (liftedEndpoint N L Z k) ∂configurationLebesgue N :=
      (lintegral_tsum fun k => (he k).aemeasurable).symm
    _ = ∫⁻ Y, euclideanField N L r s W X Y * torusField N L r t W Y Z
        ∂configurationLebesgue N := by
      simp only [torusField, ENNReal.tsum_mul_left]
    _ = ∑' k : Sector N, ∫⁻ Y, euclideanField N L r s W X (liftedEndpoint N L Y k) *
        torusField N L r t W (liftedEndpoint N L Y k) Z ∂startLaw N L :=
      SFLean.Full.W.PATH012.lintegral_configuration_tiling N L _ hF
    _ = ∫⁻ Y, ∑' k : Sector N,
        euclideanField N L r s W X (liftedEndpoint N L Y k) * torusField N L r t W Y Z
          ∂startLaw N L := by
      simp_rw [torusField_shift_left N L r t W hm hW hp]
      rw [lintegral_tsum]
      intro k
      exact (((measurable_euclideanField N L r s W hm hW).of_uncurry_left.comp
        (show Measurable (fun Y : Start N => liftedEndpoint N L Y k) by
          unfold liftedEndpoint
          fun_prop)).mul
        (measurable_torusField N L r t W hm hW).of_uncurry_right).aemeasurable
    _ = _ := by simp only [torusField, ENNReal.tsum_mul_right]

end SFLean.Full.W.AFD09

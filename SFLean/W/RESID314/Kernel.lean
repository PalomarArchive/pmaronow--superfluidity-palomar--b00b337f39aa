module

public import SFLean.W.RESID314.Weight

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID314
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

attribute [local irreducible] AFD09.euclideanField AFD09.torusField euclideanField

theorem euclideanField_torus (N : ℕ) (L : Length) (r : ℝ) (s : Duration)
    (V : R3 → ℝ) (X Y : Start N) :
    euclideanField (.torus L) N r s V X Y = AFD09.euclideanField N L r s V X Y := by
  unfold euclideanField AFD09.euclideanField pathWeight AFD09.bridgeWeight
  rfl

theorem duration_val (s : Duration) : duration s.val = s := by
  apply Subtype.ext
  simp [duration, s.property]

theorem canonical_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    (fun i => canonical (.torus L) (liftedEndpoint N L Y k i)) =
      fun i => canonical (.torus L) (Y i) := by
  ext i c
  change (QuotientAddGroup.equivIcoMod L.property 0
    (((Y i c + L.val * (k i c : ℝ)) : ℝ) : AddCircle L.val)).val = _
  rw [AddCircle.coe_add, PATH011.period_mul_zero, add_zero]
  rfl

theorem fieldKernel_integral (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (hg : IsOpen (physicalRegion g)) (V : R3 → ℝ) (X Y : Start N) :
    fieldKernel g N r s.val V X Y =
      ∫⁻ x, pathWeight g N r s V x ∂freeBridge g N s.val X Y := by
  rw [fieldKernel, ← lintegral_indicator (F2SAN006.survival_open g N r hg).measurableSet]
  rfl

theorem containerField_eq (U : Set R3) (N : ℕ) (r : ℝ) (s : Duration)
    (hU : IsOpen U) (V : R3 → ℝ) (X Y : Start N) :
    euclideanField (.container U) N r s V X Y =
      fieldKernel (.container U) N r s.val V X Y := by
  rw [fieldKernel_integral (.container U) N r s hU, freeBridge, duration_val]
  unfold euclideanField
  rfl

theorem measurable_fieldKernel (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V) :
    Measurable (fun p : Start N × Start N => fieldKernel g N r u V p.1 p.2) := by
  have hK : Measurable (fun p : Start N × Start N =>
      (freeBridge g N u p.1 p.2).restrict (survival g N r)) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.restrict_apply hS]
    exact (Measure.measurable_coe
      (hS.inter (F2SAN006.survival_open g N r hg).measurableSet)).comp
      (F2SAN006.measurable_freeBridge g N u)
  exact (Measure.measurable_lintegral
    ((AMM25.measurable_timePotential hV).const_mul u).exp.ennreal_ofReal).comp hK

theorem fieldKernel_permute (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    fieldKernel g N r s.val V (fun i => X (π i)) (fun i => Y (π i)) =
      fieldKernel g N r s.val V X Y := by
  cases g with
  | torus L =>
    rw [← AFD09.torusField_eq, ← AFD09.torusField_eq]
    exact AFD09.torusField_permute N L r s V hV.1 hV.2.1 X Y π
  | container U =>
    rw [← containerField_eq U N r s hg, ← containerField_eq U N r s hg]
    exact euclideanField_permute (.container U) N r s hg hV X Y π

theorem torus_marked_split (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    {V : R3 → ℝ} (hV : boundedField (.torus L) V) (X Z : Start N)
    (F : Start N → ℝ≥0∞) (hF : Measurable F)
    (hperiod : ∀ Y k, F (liftedEndpoint N L Y k) = F Y) :
    (∫⁻ x, F (x (prefixTime s t oneTime)) * pathWeight (.torus L) N r (addDuration s t) V x
      ∂freeBridge (.torus L) N (s.val+t.val) X Z) =
    ∫⁻ Y, F Y * (fieldKernel (.torus L) N r s.val V X Y *
      fieldKernel (.torus L) N r t.val V Y Z) ∂startLaw N L := by
  have he (k : Sector N) : Measurable (fun Y =>
      F Y * (AFD09.euclideanField N L r s V X Y *
        AFD09.euclideanField N L r t V Y (liftedEndpoint N L Z k))) :=
    hF.mul ((AFD09.measurable_euclideanField N L r s V hV.1 hV.2.1).of_uncurry_left.mul
      (AFD09.measurable_euclideanField N L r t V hV.1 hV.2.1).of_uncurry_right)
  have hH : Measurable (fun Y => F Y * (AFD09.euclideanField N L r s V X Y *
      AFD09.torusField N L r t V Y Z)) :=
    hF.mul ((AFD09.measurable_euclideanField N L r s V hV.1 hV.2.1).of_uncurry_left.mul
      (AFD09.measurable_torusField N L r t V hV.1 hV.2.1).of_uncurry_right)
  have hd : duration (s.val+t.val) = addDuration s t :=
    duration_val (addDuration s t)
  calc
    _ = ∑' k : Sector N, ∫⁻ Y, F Y * (AFD09.euclideanField N L r s V X Y *
        AFD09.euclideanField N L r t V Y (liftedEndpoint N L Z k))
          ∂configurationLebesgue N := by
      rw [freeBridge, hd, lintegral_sum_measure]
      apply tsum_congr
      intro k
      have h := euclidean_marked_split (.torus L) N r s t
        isOpen_univ hV X (liftedEndpoint N L Z k) F hF
      simp only [euclideanField_torus] at h
      exact h
    _ = ∫⁻ Y, ∑' k : Sector N, F Y * (AFD09.euclideanField N L r s V X Y *
        AFD09.euclideanField N L r t V Y (liftedEndpoint N L Z k))
          ∂configurationLebesgue N :=
      (lintegral_tsum fun k => (he k).aemeasurable).symm
    _ = ∫⁻ Y, F Y * (AFD09.euclideanField N L r s V X Y *
        AFD09.torusField N L r t V Y Z) ∂configurationLebesgue N := by
      simp only [AFD09.torusField, ENNReal.tsum_mul_left]
    _ = ∑' k : Sector N, ∫⁻ Y,
        F (liftedEndpoint N L Y k) *
        (AFD09.euclideanField N L r s V X (liftedEndpoint N L Y k) *
        AFD09.torusField N L r t V (liftedEndpoint N L Y k) Z) ∂startLaw N L :=
      PATH012.lintegral_configuration_tiling N L _ hH
    _ = ∫⁻ Y, ∑' k : Sector N, F Y *
        (AFD09.euclideanField N L r s V X (liftedEndpoint N L Y k) *
        AFD09.torusField N L r t V Y Z) ∂startLaw N L := by
      simp_rw [hperiod, AFD09.torusField_shift_left N L r t V hV.1 hV.2.1 hV.2.2]
      rw [lintegral_tsum]
      intro k
      have hl : Measurable (fun Y : Start N =>
          AFD09.euclideanField N L r s V X (liftedEndpoint N L Y k)) :=
        (AFD09.measurable_euclideanField N L r s V hV.1 hV.2.1).comp
          (show Measurable (fun Y : Start N => (X, liftedEndpoint N L Y k))
            by unfold liftedEndpoint; fun_prop)
      have hr : Measurable (fun Y : Start N => AFD09.torusField N L r t V Y Z) :=
        (AFD09.measurable_torusField N L r t V hV.1 hV.2.1).of_uncurry_right
      have hk : Measurable (fun Y : Start N => F Y *
          (AFD09.euclideanField N L r s V X (liftedEndpoint N L Y k) *
          AFD09.torusField N L r t V Y Z)) := hF.mul (hl.mul hr)
      exact hk.aemeasurable
    _ = _ := by
      simp only [← AFD09.torusField_eq, AFD09.torusField,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem marked_field_split (g : Geometry) (N : ℕ) (r : ℝ) (s t : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (X Z : Start N) (F : Start N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (configurationAt g x (prefixTime s t oneTime)) *
      pathWeight g N r (addDuration s t) V x
      ∂freeBridge g N (s.val+t.val) X Z) =
    ∫⁻ Y, F (fun i => canonical g (Y i)) *
      (fieldKernel g N r s.val V X Y * fieldKernel g N r t.val V Y Z)
      ∂positionLaw g N := by
  have hFc := hF.comp (CMM25.measurable_configuration_canonical g N)
  cases g with
  | torus L =>
    exact torus_marked_split N L r s t hV X Z _ hFc
      (fun Y k => congrArg F (canonical_liftedEndpoint N L Y k))
  | container U =>
    have hd : duration (s.val+t.val) = addDuration s t := duration_val (addDuration s t)
    rw [freeBridge, hd]
    change (∫⁻ x, F (x (prefixTime s t oneTime)) *
      pathWeight (.container U) N r (addDuration s t) V x
      ∂euclideanBridge N (addDuration s t) X Z) =
      ∫⁻ Y, F Y * (fieldKernel (.container U) N r s.val V X Y *
        fieldKernel (.container U) N r t.val V Y Z) ∂configurationLebesgue N
    simp_rw [← containerField_eq U N r s hg, ← containerField_eq U N r t hg]
    exact euclidean_marked_split (.container U) N r s t hg hV X Z F hF

theorem fieldKernel_split (g : Geometry) (N : ℕ) (r : ℝ) (s t : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (X Z : Start N) :
    (∫⁻ Y, fieldKernel g N r s.val V X Y * fieldKernel g N r t.val V Y Z
      ∂positionLaw g N) = fieldKernel g N r (s.val+t.val) V X Z := by
  change _ = fieldKernel g N r (addDuration s t).val V X Z
  rw [fieldKernel_integral g N r (addDuration s t) hg]
  have h := (marked_field_split g N r s t hg hV X Z (fun _ => 1) measurable_const).symm
  simp only [one_mul] at h
  exact h

end SFLean.Full.W.RESID314

module

public import SFLean.W.RESID20.PeriodicWeight
public import SFLean.W.RESID20.Support
public import SFLean.W.AMM17.Geometry
public import SFLean.W.AFD09.Torus

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20
open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def mixedTorus (a : Application) (W : R3 → ℝ) (u : Duration)
    (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) : ℝ≥0∞ :=
  ∑' k : Sector a.q.N, mixedEuclidean a W u σ X
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k)

theorem mixedTorus_eq (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedTorus a W u σ X Y = mixedFieldKernel a W u.val σ X Y := by
  rw [mixedFieldKernel_weight a ha]
  have hd (i : Fin a.q.N) : duration (kineticCoefficient 3 σ i * u.val) = kineticTime a σ u i := by
    apply Subtype.ext
    have hp : 0 < kineticCoefficient 3 σ i * u.val := (kineticTime a σ u i).property
    simp only [duration, hp, ite_true]
    rfl
  have (i : Fin a.q.N) : IsFiniteMeasure
      (Measure.sum (fun k : Sector 1 => euclideanBridge 1 (kineticTime a σ u i)
        (fun _ => X i) (liftedEndpoint 1 (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => Y i) k))) := by
    have h := SFLean.Full.W.F2SAN005.freeBridge_finite
      (.torus (SFLean.Full.Contrib.SUPT.length a.q)) 1 (kineticCoefficient 3 σ i * u.val)
        (fun _ => X i) (fun _ => Y i)
    simpa only [freeBridge, hd] using h
  have (i : Fin a.q.N) (k : Sector 1) : IsFiniteMeasure
      (euclideanBridge 1 (kineticTime a σ u i) (fun _ => X i)
        (liftedEndpoint 1 (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => Y i) k)) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  change _ = ∫⁻ w, sectorWeight a W u.val σ w ∂Measure.pi (fun i => Measure.sum
    (fun k : Sector 1 => euclideanBridge 1 (duration (kineticCoefficient 3 σ i * u.val))
      (fun _ => X i) (liftedEndpoint 1 (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => Y i) k)))
  simp_rw [hd]
  rw [SFLean.Full.W.F2SAN005.pi_sum_finite, lintegral_sum_measure]
  rw [← (SFLean.Full.W.F2SAN005.sectorSingleEquiv a.q.N).tsum_eq]
  unfold mixedTorus mixedEuclidean
  apply tsum_congr
  intro k
  rfl

attribute [local irreducible] mixedEuclidean mixedTorus mixedFieldKernel

theorem measurable_mixedTorus (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N => mixedTorus a W u σ p.1 p.2) := by
  simp only [mixedTorus_eq a ha]
  exact SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW u.val σ

theorem mixedTorus_shift_left (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) (l : Sector a.q.N) :
    mixedTorus a W u σ (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X l) Y =
      mixedTorus a W u σ X Y := by
  unfold mixedTorus
  rw [← (Equiv.addRight l).tsum_eq (fun k => mixedEuclidean a W u σ
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X l)
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k))]
  apply tsum_congr
  intro k
  change mixedEuclidean a W u σ
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X l)
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y (k + l)) = _
  rw [← SFLean.Full.W.AFD09.liftedEndpoint_add]
  exact mixedEuclidean_shift a ha W hW u σ l X _

theorem mixedTorus_reverse (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedTorus a W u σ X Y = mixedTorus a W u σ Y X := by
  unfold mixedTorus
  rw [← (Equiv.neg (Sector a.q.N)).tsum_eq (fun k => mixedEuclidean a W u σ Y
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X k))]
  apply tsum_congr
  intro k
  have hs := mixedEuclidean_shift a ha W hW u σ k Y
    (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X (-k))
  rw [SFLean.Full.W.AFD09.liftedEndpoint_add, neg_add_cancel,
    SFLean.Full.W.AFD09.liftedEndpoint_zero] at hs
  exact (mixedEuclidean_reverse a ha W hW u σ X _).trans hs

theorem mixedTorus_half_convolution (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Z : Start a.q.N) :
    mixedTorus a W (addDuration u u) σ X Z =
      ∫⁻ Y, mixedTorus a W u σ X Y * mixedTorus a W u σ Y Z
        ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N := by
  have he (k : Sector a.q.N) : Measurable (fun Y : Start a.q.N =>
      mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Z k)) :=
    (measurable_mixedEuclidean a ha W hW u σ).of_uncurry_left.mul
      (measurable_mixedEuclidean a ha W hW u σ).of_uncurry_right
  have hF : Measurable (fun Y : Start a.q.N =>
      mixedEuclidean a W u σ X Y * mixedTorus a W u σ Y Z) :=
    (measurable_mixedEuclidean a ha W hW u σ).of_uncurry_left.mul
      (measurable_mixedTorus a ha W hW u σ).of_uncurry_right
  calc
    _ = ∑' k : Sector a.q.N, ∫⁻ Y,
        mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Z k)
        ∂configurationLebesgue a.q.N := by
      unfold mixedTorus
      exact tsum_congr fun k => mixedEuclidean_half_convolution a ha W hW u σ X _
    _ = ∫⁻ Y, ∑' k : Sector a.q.N,
        mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Z k)
        ∂configurationLebesgue a.q.N := (lintegral_tsum fun k => (he k).aemeasurable).symm
    _ = ∫⁻ Y, mixedEuclidean a W u σ X Y * mixedTorus a W u σ Y Z
        ∂configurationLebesgue a.q.N := by
      simp only [mixedTorus, ENNReal.tsum_mul_left]
    _ = ∑' k : Sector a.q.N, ∫⁻ Y,
        mixedEuclidean a W u σ X (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k) *
        mixedTorus a W u σ (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k) Z ∂startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q) :=
      SFLean.Full.W.PATH012.lintegral_configuration_tiling a.q.N (SFLean.Full.Contrib.SUPT.length a.q) _ hF
    _ = ∫⁻ Y, ∑' k : Sector a.q.N,
        mixedEuclidean a W u σ X (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k) * mixedTorus a W u σ Y Z
        ∂startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q) := by
      simp_rw [mixedTorus_shift_left a ha W hW]
      rw [lintegral_tsum]
      intro k
      exact (((measurable_mixedEuclidean a ha W hW u σ).of_uncurry_left.comp
        (show Measurable (fun Y : Start a.q.N => liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k) by
          unfold liftedEndpoint
          fun_prop)).mul
        (measurable_mixedTorus a ha W hW u σ).of_uncurry_right).aemeasurable
    _ = _ := by simp only [mixedTorus, ENNReal.tsum_mul_right]; rfl

theorem mixedFieldKernel_half_convolution (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Z : Start a.q.N) :
    (∫⁻ Y, mixedFieldKernel a W u.val σ X Y * mixedFieldKernel a W u.val σ Y Z
      ∂sectorLaw a σ) = mixedFieldKernel a W (u.val + u.val) σ X Z := by
  have hs : MeasurableSet (@colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) :=
    (SFLean.Full.W.AMM17.geometry_colorBounds a.pathJob ha.2.2).2.2.2.2.2 σ
  calc
    _ = ∫⁻ Y, mixedFieldKernel a W u.val σ X Y * mixedFieldKernel a W u.val σ Y Z
        ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N := by
      apply lintegral_sectorLaw a σ hs
      intro Y hy
      rw [mixedFieldKernel_zero_of_notMem a ha W u.val σ Y Z hy, mul_zero]
    _ = _ := by
      simpa only [mixedTorus_eq a ha, addDuration] using
        (mixedTorus_half_convolution a ha W hW u σ X Z).symm

theorem mixedFieldKernel_reverse (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedFieldKernel a W u.val σ X Y = mixedFieldKernel a W u.val σ Y X := by
  simpa only [mixedTorus_eq a ha] using mixedTorus_reverse a ha W hW u σ X Y

end SFLean.Full.W.RESID20

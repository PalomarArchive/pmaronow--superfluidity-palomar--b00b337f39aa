module

public import SFLean.W.RESID312.PeriodicWeight
public import SFLean.W.RESID312.Support
public import SFLean.W.AMM17.Geometry
public import SFLean.W.AFD09.Torus

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID312
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def mixedTorus (a : Application) (L : Length) (W : R3 → ℝ) (u : Duration)
    (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) : ℝ≥0∞ :=
  ∑' k : Sector a.q.N, mixedEuclidean a W u σ X
    (liftedEndpoint a.q.N L Y k)

theorem mixedTorus_eq (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (ha : a.Valid) (W : R3 → ℝ)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedTorus a L W u σ X Y = mixedFieldKernel a W u.val σ X Y := by
  rw [mixedFieldKernel_weight a ha]
  have hd (i : Fin a.q.N) : duration (kineticCoefficient 3 σ i * u.val) = kineticTime a σ u i := by
    apply Subtype.ext
    have hp : 0 < kineticCoefficient 3 σ i * u.val := (kineticTime a σ u i).property
    simp only [duration, hp, ite_true]
    rfl
  have (i : Fin a.q.N) : IsFiniteMeasure
      (Measure.sum (fun k : Sector 1 => euclideanBridge 1 (kineticTime a σ u i)
        (fun _ => X i) (liftedEndpoint 1 L (fun _ => Y i) k))) := by
    have h := SFLean.Full.W.F2SAN005.freeBridge_finite
      (.torus L) 1 (kineticCoefficient 3 σ i * u.val)
        (fun _ => X i) (fun _ => Y i)
    simpa only [freeBridge, hd] using h
  have (i : Fin a.q.N) (k : Sector 1) : IsFiniteMeasure
      (euclideanBridge 1 (kineticTime a σ u i) (fun _ => X i)
        (liftedEndpoint 1 L (fun _ => Y i) k)) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  rw [hg]
  change _ = ∫⁻ w, sectorWeight a W u.val σ w ∂Measure.pi (fun i => Measure.sum
    (fun k : Sector 1 => euclideanBridge 1 (duration (kineticCoefficient 3 σ i * u.val))
      (fun _ => X i) (liftedEndpoint 1 L (fun _ => Y i) k)))
  simp_rw [hd]
  rw [SFLean.Full.W.F2SAN005.pi_sum_finite, lintegral_sum_measure]
  rw [← (SFLean.Full.W.F2SAN005.sectorSingleEquiv a.q.N).tsum_eq]
  unfold mixedTorus mixedEuclidean
  apply tsum_congr
  intro k
  rfl

attribute [local irreducible] mixedEuclidean mixedTorus mixedFieldKernel

theorem measurable_mixedTorus (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N => mixedTorus a L W u σ p.1 p.2) := by
  simp only [mixedTorus_eq a L hg ha]
  exact SFLean.Full.W.CMM24.measurable_mixedFieldKernel a ha W hW u.val σ

theorem mixedTorus_shift_left (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) (l : Sector a.q.N) :
    mixedTorus a L W u σ (liftedEndpoint a.q.N L X l) Y =
      mixedTorus a L W u σ X Y := by
  unfold mixedTorus
  rw [← (Equiv.addRight l).tsum_eq (fun k => mixedEuclidean a W u σ
    (liftedEndpoint a.q.N L X l)
    (liftedEndpoint a.q.N L Y k))]
  apply tsum_congr
  intro k
  change mixedEuclidean a W u σ
    (liftedEndpoint a.q.N L X l)
    (liftedEndpoint a.q.N L Y (k + l)) = _
  rw [← SFLean.Full.W.AFD09.liftedEndpoint_add]
  exact mixedEuclidean_shift a L hg ha W hW u σ l X _

theorem mixedTorus_reverse (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedTorus a L W u σ X Y = mixedTorus a L W u σ Y X := by
  unfold mixedTorus
  rw [← (Equiv.neg (Sector a.q.N)).tsum_eq (fun k => mixedEuclidean a W u σ Y
    (liftedEndpoint a.q.N L X k))]
  apply tsum_congr
  intro k
  have hs := mixedEuclidean_shift a L hg ha W hW u σ k Y
    (liftedEndpoint a.q.N L X (-k))
  rw [SFLean.Full.W.AFD09.liftedEndpoint_add, neg_add_cancel,
    SFLean.Full.W.AFD09.liftedEndpoint_zero] at hs
  exact (mixedEuclidean_reverse a ha W hW u σ X _).trans hs

theorem mixedTorus_half_convolution (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Z : Start a.q.N) :
    mixedTorus a L W (addDuration u u) σ X Z =
      ∫⁻ Y, mixedTorus a L W u σ X Y * mixedTorus a L W u σ Y Z
        ∂startLaw a.q.N L := by
  have he (k : Sector a.q.N) : Measurable (fun Y : Start a.q.N =>
      mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y (liftedEndpoint a.q.N L Z k)) :=
    (measurable_mixedEuclidean a ha W hW u σ).of_uncurry_left.mul
      (measurable_mixedEuclidean a ha W hW u σ).of_uncurry_right
  have hF : Measurable (fun Y : Start a.q.N =>
      mixedEuclidean a W u σ X Y * mixedTorus a L W u σ Y Z) :=
    (measurable_mixedEuclidean a ha W hW u σ).of_uncurry_left.mul
      (measurable_mixedTorus a L hg ha W hW u σ).of_uncurry_right
  calc
    _ = ∑' k : Sector a.q.N, ∫⁻ Y,
        mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y (liftedEndpoint a.q.N L Z k)
        ∂configurationLebesgue a.q.N := by
      unfold mixedTorus
      exact tsum_congr fun k => mixedEuclidean_half_convolution a ha W hW u σ X _
    _ = ∫⁻ Y, ∑' k : Sector a.q.N,
        mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y (liftedEndpoint a.q.N L Z k)
        ∂configurationLebesgue a.q.N := (lintegral_tsum fun k => (he k).aemeasurable).symm
    _ = ∫⁻ Y, mixedEuclidean a W u σ X Y * mixedTorus a L W u σ Y Z
        ∂configurationLebesgue a.q.N := by
      simp only [mixedTorus, ENNReal.tsum_mul_left]
    _ = ∑' k : Sector a.q.N, ∫⁻ Y,
        mixedEuclidean a W u σ X (liftedEndpoint a.q.N L Y k) *
        mixedTorus a L W u σ (liftedEndpoint a.q.N L Y k) Z ∂startLaw a.q.N L :=
      SFLean.Full.W.PATH012.lintegral_configuration_tiling a.q.N L _ hF
    _ = ∫⁻ Y, ∑' k : Sector a.q.N,
        mixedEuclidean a W u σ X (liftedEndpoint a.q.N L Y k) * mixedTorus a L W u σ Y Z
        ∂startLaw a.q.N L := by
      simp_rw [mixedTorus_shift_left a L hg ha W hW]
      rw [lintegral_tsum]
      intro k
      exact (((measurable_mixedEuclidean a ha W hW u σ).of_uncurry_left.comp
        (show Measurable (fun Y : Start a.q.N => liftedEndpoint a.q.N L Y k) by
          unfold liftedEndpoint
          fun_prop)).mul
        (measurable_mixedTorus a L hg ha W hW u σ).of_uncurry_right).aemeasurable
    _ = _ := by simp only [mixedTorus, ENNReal.tsum_mul_right]

end SFLean.Full.W.RESID312

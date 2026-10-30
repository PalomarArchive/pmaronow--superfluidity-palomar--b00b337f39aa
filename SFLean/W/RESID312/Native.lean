module

public import SFLean.W.RESID312.Torus
public import SFLean.W.AMM19.Field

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

theorem mixedEuclidean_eq_container (a : Application) (ha : a.Valid)
    (U : Set R3) (hg : a.q.geometry = .container U) (W : R3 → ℝ)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedEuclidean a W u σ X Y = mixedFieldKernel a W u.val σ X Y := by
  rw [mixedFieldKernel_weight a ha]
  have hd (i : Fin a.q.N) : duration (kineticCoefficient 3 σ i * u.val) =
      kineticTime a σ u i := by
    apply Subtype.ext
    have hp : 0 < kineticCoefficient 3 σ i * u.val := (kineticTime a σ u i).property
    simp only [duration, hp, ite_true]
    rfl
  simp only [hg, freeBridge, hd, mixedEuclidean]

theorem mixedFieldKernel_half_convolution (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Z : Start a.q.N) :
    (∫⁻ Y, mixedFieldKernel a W u.val σ X Y * mixedFieldKernel a W u.val σ Y Z
      ∂sectorLaw a σ) = mixedFieldKernel a W (u.val + u.val) σ X Z := by
  have hs : MeasurableSet (@colorAllowed R3 _ a.q.N (a.nstar + 1) a.geometry σ) :=
    (SFLean.Full.W.AMM19.pathColorBounds a ha).2.2.2.2.2 σ
  calc
    _ = ∫⁻ Y, mixedFieldKernel a W u.val σ X Y * mixedFieldKernel a W u.val σ Y Z
        ∂positionLaw a.q.geometry a.q.N := by
      apply lintegral_sectorLaw a σ hs
      intro Y hy
      rw [mixedFieldKernel_zero_of_notMem a ha W u.val σ Y Z hy, mul_zero]
    _ = _ := by
      cases hg : a.q.geometry with
      | torus L =>
        have h := (mixedTorus_half_convolution a L hg ha W hW u σ X Z).symm
        simpa only [mixedTorus_eq a L hg ha, addDuration, hg, positionLaw] using h
      | container U =>
        have h := (mixedEuclidean_half_convolution a ha W hW u σ X Z).symm
        simpa only [mixedEuclidean_eq_container a ha U hg, addDuration, hg, positionLaw]
          using h

theorem mixedFieldKernel_reverse (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedFieldKernel a W u.val σ X Y = mixedFieldKernel a W u.val σ Y X := by
  cases hg : a.q.geometry with
  | torus L =>
    simpa only [mixedTorus_eq a L hg ha] using mixedTorus_reverse a L hg ha W hW u σ X Y
  | container U =>
    simpa only [mixedEuclidean_eq_container a ha U hg] using
      mixedEuclidean_reverse a ha W hW u σ X Y

end SFLean.Full.W.RESID312

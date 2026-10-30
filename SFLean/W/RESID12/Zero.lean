module

public import SFLean.W.RESID12.Mass

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy

theorem coordinateJet_kinetic_zero {g : Geometry} (hg : geometryValid g)
    {J a b : ℕ} {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (he : MeasurableEmbedding F) (d : Direction a → Direction J)
    (r : ℝ) (u : Jet g J) (hu : u.1 = 0)
    (hform : ∀ᵐ Y ∂configLaw g b,
      coordinateJet F d u Y ∈ formDomain g r a univ true) :
    (∑ p : Direction a, ‖u.2 (d p)‖ ^ 2) = 0 := by
  have hz : (∫ Y, ‖coordinateScalar F u.1 Y‖ ^ 2 ∂configLaw g b) = 0 := by
    rw [coordinateScalar_integral hF he, hu, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hae : ∀ᵐ Y ∂configLaw g b, ‖coordinateScalar F u.1 Y‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (coordinateScalar_integrable hF u.1)).mp hz
  rw [← coordinateJet_integral hF he]
  apply integral_eq_zero_of_ae
  filter_upwards [hae, hform] with Y hY hD
  have hs : (coordinateJet F d u Y).1 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hY)
  have hzero : coordinateJet F d u Y = 0 :=
    THW021.ScalarInjectivityStatement_holds g hg r a univ true _ _ hD
      (subset_closure (THW019.smoothCore_zero g r a univ true)) hs
  simp only [hzero, kinetic, Prod.snd_zero, Pi.zero_apply, norm_zero,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]

theorem kinetic_zero_of_slices {g : Geometry} (hg : geometryValid g)
    {i J : ℕ} (hi : i ≤ J) (r : ℝ) (u : Jet g J) (hu : u.1 = 0)
    (hl : ∀ᵐ Y ∂configLaw g (J-i),
      coordinateJet (leftCoordinates hi) (leftDirection hi) u Y ∈ formDomain g r i univ true)
    (hr : ∀ᵐ X ∂configLaw g i,
      coordinateJet (rightCoordinates hi) (rightDirection hi) u X ∈
        formDomain g r (J-i) univ true) : kinetic u = 0 := by
  rw [← directions_split hi u,
    coordinateJet_kinetic_zero hg (leftCoordinates_preserving g hi)
      (leftCoordinates_embedding hi) (leftDirection hi) r u hu hl,
    coordinateJet_kinetic_zero hg (rightCoordinates_preserving g hi)
      (rightCoordinates_embedding hi) (rightDirection hi) r u hu hr,
    zero_add]

end SFLean.Full.W.RESID12

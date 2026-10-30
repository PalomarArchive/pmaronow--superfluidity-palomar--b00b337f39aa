module

public import SFLean.W.RESID228.MaskFactors
public import SFLean.W.RESID12.Coordinates

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.RESID12 SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem coordinate_color_product {g : Geometry} {J a b : ℕ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) (s : Finset (Fin J))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (d : Direction a → Direction J) {G : Config a → ℝ} (hG : multiplierValid g a G)
    (c : Config b → ℝ)
    (hfactor : ∀ X Y, colorFactor m s (F (X,Y)) = c Y * G X)
    (hder : ∀ᵐ Y ∂configLaw g b, ∀ᵐ X ∂configLaw g a, ∀ p : Direction a,
      colorDerivative m s (d p) (F (X,Y)) =
        c Y * fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)))
    (u : Jet g J) :
    ∀ᵐ Y ∂configLaw g b,
      coordinateJet F d (colorJet hm s u) Y =
        (c Y : ℂ) • realOnJet hG (coordinateJet F d u Y) := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  have hpull {P : Config J → Prop} (hP : ∀ᵐ X ∂configLaw g J, P X) :
      ∀ᵐ Y ∂configLaw g b, ∀ᵐ X ∂configLaw g a, P (F (X,Y)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hF.quasiMeasurePreserving.ae hP))
  have hscalar : (colorJet hm s u).1 =ᵐ[configLaw g J] fun X =>
      (colorFactor m s X : ℂ) * u.1 X := colorMultiplier_coe hm s u.1
  have hs := hpull hscalar
  have hd := ae_all_iff.mpr fun p : Direction a => hpull (colorJet_snd_coe hm s u (d p))
  have hds := ae_all_iff.mpr fun p : Direction a => coordinateScalar_coe hF (u.2 (d p))
  have hdt := ae_all_iff.mpr fun p : Direction a =>
    coordinateScalar_coe hF ((colorJet hm s u).2 (d p))
  filter_upwards [hs, hd, hds, hdt, hder,
    coordinateScalar_coe hF u.1, coordinateScalar_coe hF (colorJet hm s u).1]
      with Y hs hd hds hdt hder hsource htarget
  apply Prod.ext
  · change coordinateScalar F (colorJet hm s u).1 Y =
      (c Y : ℂ) • realOnScalar hG (coordinateScalar F u.1 Y)
    apply Lp.ext
    filter_upwards [htarget, hsource, hs,
      realOnScalar_coe hG (coordinateScalar F u.1 Y),
      Lp.coeFn_smul (c Y : ℂ) (realOnScalar hG (coordinateScalar F u.1 Y))]
        with X ht hu hc hr hsm
    rw [ht, hc, hfactor, hsm, Pi.smul_apply, smul_eq_mul, hr, hu, Complex.ofReal_mul]
    ring
  · funext p
    change coordinateScalar F ((colorJet hm s u).2 (d p)) Y =
      (c Y : ℂ) • (realOnScalar hG (coordinateScalar F (u.2 (d p)) Y) +
        realDerivativeScalar hG p (coordinateScalar F u.1 Y))
    apply Lp.ext
    filter_upwards [hdt p, hds p, hsource, hd p, hder,
      realOnScalar_coe hG (coordinateScalar F (u.2 (d p)) Y),
      realDerivativeScalar_coe hG p (coordinateScalar F u.1 Y),
      Lp.coeFn_add (realOnScalar hG (coordinateScalar F (u.2 (d p)) Y))
        (realDerivativeScalar hG p (coordinateScalar F u.1 Y)),
      Lp.coeFn_smul (c Y : ℂ)
        (realOnScalar hG (coordinateScalar F (u.2 (d p)) Y) +
          realDerivativeScalar hG p (coordinateScalar F u.1 Y))]
        with X ht hu hs hd hder hr hD hadd hsm
    rw [ht, hd, hfactor, hder p, hsm, Pi.smul_apply, smul_eq_mul, hadd,
      Pi.add_apply, hr, hD, hu, hs, Complex.ofReal_mul, Complex.ofReal_mul]
    ring

end SFLean.Full.W.RESID228

module

public import SFLean.W.CFD31.SliceLeft
public import SFLean.W.AFD27.Permutation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

theorem coordinateSlice_permute {g : Geometry} {J a b : ℕ}
    {F F' : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (hF' : MeasurePreserving F' ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (π : Equiv.Perm (Fin J)) (he : ∀ W t, F' W t = F W (π t)) (u : Scalar g J) :
    ∀ᵐ Z ∂configLaw g b,
      coordinateSlice F' u Z = coordinateSlice F (AFD27.permuteScalar g π u) Z := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  have hp := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hF.quasiMeasurePreserving.ae (AFD27.permuteScalar_coe g π u)))
  filter_upwards [coordinateSlice_coe hF' u,
    coordinateSlice_coe hF (AFD27.permuteScalar g π u), hp] with Z h1 h2 h3
  apply Lp.ext
  filter_upwards [h1, h2, h3] with X hx1 hx2 hx3
  change AFD27.permuteScalar g π u (F (X,Z)) =
    u (fun i => F (X,Z) (π i)) at hx3
  rw [hx1, hx2, hx3]
  exact congrArg u (funext (he (X,Z)))

theorem coordinateJetSlice_permute {g : Geometry} {J a b : ℕ}
    {F F' : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (hF' : MeasurePreserving F' ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (π : Equiv.Perm (Fin J)) (he : ∀ W t, F' W t = F W (π t))
    (ι : Fin a → Fin J) (u : Jet g J) :
    ∀ᵐ Z ∂configLaw g b, coordinateJetSlice F' ι u Z =
      coordinateJetSlice F (π ∘ ι) (AFD27.permuteJet g π u) Z := by
  have h0 := coordinateSlice_permute hF hF' π he u.1
  have h1 := ae_all_iff.mpr fun p : Direction a =>
    coordinateSlice_permute hF hF' π he (u.2 (ι p.1,p.2))
  filter_upwards [h0, h1] with Z hz hp
  apply Prod.ext hz
  funext p
  change coordinateSlice F' (u.2 (ι p.1,p.2)) Z =
    coordinateSlice F (AFD27.permuteScalar g π (u.2 (π.symm (π (ι p.1)),p.2))) Z
  simpa only [Equiv.symm_apply_apply] using hp p

def swappedMasks (m : Masks) : Masks := ⟨m.outside, m.inside⟩

theorem swappedMasks_valid {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) : masksValid g univ (swappedMasks m) := by
  obtain ⟨L, hi, ho⟩ := hm.1
  exact ⟨⟨L, ho, hi⟩, hm.2.2.1, hm.2.1, fun x => by
    dsimp only [swappedMasks]
    linarith [hm.2.2.2.1 x], subset_univ _⟩

theorem swapped_colorJet {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (s : Finset (Fin J)) (u : Jet g J) :
    AFD27.colorJet hm sᶜ u = AFD27.colorJet (swappedMasks_valid hm) s u := by
  have hf (X : Config J) : colorFactor m sᶜ X = colorFactor (swappedMasks m) s X := by
    simp [colorFactor, swappedMasks]
  have hd (p : Direction J) (X : Config J) :
      AFD27.colorDerivative m sᶜ p X =
        AFD27.colorDerivative (swappedMasks m) s p X := by
    simp [AFD27.colorDerivative, AFD27.choice, AFD27.choiceDerivative, swappedMasks]
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [colorMultiplier_coe hm sᶜ u.1,
      colorMultiplier_coe (swappedMasks_valid hm) s u.1] with X h1 h2
    exact h1.trans ((congrArg (fun t : ℝ => (t : ℂ) * u.1 X) (hf X)).trans h2.symm)
  · funext p
    apply Lp.ext
    filter_upwards [AFD27.colorJet_snd_coe hm sᶜ u p,
      AFD27.colorJet_snd_coe (swappedMasks_valid hm) s u p] with X h1 h2
    rw [h1, h2, hf, hd]

end SFLean.Full.W.CFD31

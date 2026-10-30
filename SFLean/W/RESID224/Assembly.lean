module

public import SFLean.W.RESID224.Multiplier
public import SFLean.W.RESID224.Coordinates
public import SFLean.W.RESID224.Factors

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID224

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.RESID11 SFLean.Full.W.THW071

theorem outsideCoordinates_ae {g : Geometry} {J : ℕ} (j : Fin (J+1))
    {P : Config J → Prop} (h : ∀ᵐ W ∂configLaw g J, P W) :
    ∀ᵐ Z ∂configLaw g j.val, ∀ᵐ X ∂configLaw g (J-j.val),
      P (outsideCoordinates j (X,Z)) := by
  let := THW008.configLaw_sigmaFinite g j.val
  let := THW008.configLaw_sigmaFinite g (J-j.val)
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := configLaw g j.val)
      (ν := configLaw g (J-j.val))).quasiMeasurePreserving.ae
        ((outsideCoordinates_measurePreserving g j).quasiMeasurePreserving.ae h))

theorem outside_colorSlice_eq {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (j : Fin (J+1))
    (A : Jet g (J-j.val) →L[ℂ] Jet g (J-j.val))
    (hA : ∀ v, ∀ᵐ X ∂configLaw g (J-j.val),
      (A v).1 X = (blockFactor m.outside X : ℂ) * v.1 X)
    (hD : ∀ v p, ∀ᵐ X ∂configLaw g (J-j.val),
      (A v).2 p X = (blockFactor m.outside X : ℂ) * v.2 p X +
        ((∏ k ∈ Finset.univ.erase p.1, m.outside (X k)) *
          fderiv ℝ m.outside (X p.1) (Pi.single p.2 1) : ℝ) * v.1 X)
    (u : Jet g J) :
    ∀ᵐ Z ∂configLaw g j.val,
      coordinateJetSlice (outsideCoordinates j) (outsideIndex j)
        (AFD27.colorJet hm (firstLabels J j.val) u) Z =
          (blockFactor m.inside Z : ℂ) •
            A (coordinateJetSlice (outsideCoordinates j) (outsideIndex j) u Z) := by
  let F := outsideCoordinates j
  let ι := outsideIndex j
  let V := coordinateJetSlice F ι u
  let C := AFD27.colorJet hm (firstLabels J j.val) u
  have hF := outsideCoordinates_measurePreserving g j
  have hc : ∀ᵐ Z ∂configLaw g j.val, ∀ᵐ X ∂configLaw g (J-j.val),
      C.1 (F (X,Z)) = (colorFactor m (firstLabels J j.val) (F (X,Z)) : ℂ) *
        u.1 (F (X,Z)) := outsideCoordinates_ae j
          (colorMultiplier_coe hm (firstLabels J j.val) u.1)
  have hd := ae_all_iff.mpr (fun p : Direction (J-j.val) => outsideCoordinates_ae j
    (AFD27.colorJet_snd_coe hm (firstLabels J j.val) u (ι p.1,p.2)))
  have hidx (q : Fin (J-j.val)) :
      Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) (Fin.natAdd j.val q) = ι q := by
    apply Fin.ext
    rfl
  have hf (Z : Config j.val) (X : Config (J-j.val)) :
      colorFactor m (firstLabels J j.val) (F (X,Z)) =
        blockFactor m.inside Z * blockFactor m.outside X := by
    rw [colorFactor_firstLabels]
    exact sectorFactor_join (Nat.le_of_lt_succ j.isLt) m Z X
  have hdf (Z : Config j.val) (X : Config (J-j.val)) (p : Direction (J-j.val)) :
      AFD27.colorDerivative m (firstLabels J j.val) (ι p.1,p.2) (F (X,Z)) =
        blockFactor m.inside Z * (∏ k ∈ Finset.univ.erase p.1, m.outside (X k)) *
          fderiv ℝ m.outside (X p.1) (Pi.single p.2 1) := by
    change AFD27.colorDerivative m (firstLabels J j.val) (ι p.1,p.2)
      (Fin.append Z X ∘ Fin.cast (Nat.add_sub_of_le
        (Nat.le_of_lt_succ j.isLt)).symm) = _
    simpa only [hidx] using colorDerivative_right
      (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) m Z X p
  filter_upwards [coordinateJetSlice_coe_ae hF ι u,
    coordinateJetSlice_coe_ae hF ι C, hc, hd] with Z hu hC hc hd
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [hC.1, hu.1, hc, hA (V Z),
      Lp.coeFn_smul (blockFactor m.inside Z : ℂ) (A (V Z)).1] with X h1 h2 h3 h4 h5
    change (coordinateJetSlice F ι C Z).1 X =
      ((blockFactor m.inside Z : ℂ) • (A (V Z)).1) X
    change (V Z).1 X = u.1 (F (X,Z)) at h2
    rw [h1, h3, h5, Pi.smul_apply, smul_eq_mul, h4, h2, hf, Complex.ofReal_mul]
    ring
  · funext p
    apply Lp.ext
    filter_upwards [hC.2 p, hu.1, hu.2 p, hd p, hD (V Z) p,
      Lp.coeFn_smul (blockFactor m.inside Z : ℂ) ((A (V Z)).2 p)]
        with X h1 h2 h3 h4 h5 h6
    change (coordinateJetSlice F ι C Z).2 p X =
      ((blockFactor m.inside Z : ℂ) • (A (V Z)).2 p) X
    change (V Z).1 X = u.1 (F (X,Z)) at h2
    change (V Z).2 p X = u.2 (ι p.1,p.2) (F (X,Z)) at h3
    change C.2 (ι p.1,p.2) (F (X,Z)) = _ at h4
    rw [h1, h4, h6, Pi.smul_apply, smul_eq_mul, h5, h2, h3, hf, hdf]
    simp only [Complex.ofReal_mul]
    ring

theorem OutsideSliceDomainStatement_holds :
    SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement := by
  intro g _ r J O _ m hm j u hu
  obtain ⟨A, hAd, hA, hD⟩ := outsideJet_exists hm (J-j.val)
  filter_upwards [outside_uncolored_mem_formDomain j hu,
    outside_colorSlice_eq hm j A hA hD u] with Z hZ he
  rw [he]
  exact (THW019.formSubmodule g r (J-j.val) univ true).smul_mem _
    (hAd r univ true _ hZ)

end SFLean.Full.W.RESID224

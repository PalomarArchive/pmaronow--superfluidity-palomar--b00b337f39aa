module

public import SFLean.Full.Contrib.RESID410.Transport
public import SFLean.W.RESID325.Symmetry
public import SFLean.W.RESID319.Maps
public import SFLean.W.AFD08.FieldRows

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID410
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Contrib.RESID410
open SFLean.Full.Thermal.Energy

theorem LabelledWeakExtensionStatement_of_transport
    (hdom : LabelledDomainTransportStatement)
    (hkin : LabelledKineticTransportStatement)
    (hpot : LabelledPotentialTransportStatement) :
    SFLean.Full.Contrib.RESID4.LabelledWeakExtensionStatement := by
  intro q hp J hJ hJN hn W hW D L hmodel e u hu f hf
  have hul : u ∈ formDomain (energy q).geometry (radius (energy q)) J univ false :=
    bosonicDomain_subset_labelled _ _ _ _ hu.1
  have hfield := hmodel.2.2.2
  have hR : labelledRestriction q J u.1 = carrierRestriction q J f := by
    rw [hf]
    rfl
  have hmem : carrierRestriction q J f ∈ Thermal.Sandwich.formDomain L := by
    rw [hfield.1, ← hR]
    exact (hdom q hp J D hmodel.2.1).1 u hul
  refine ⟨hmem, ?_⟩
  intro z hz
  have hz' : z ∈ Thermal.Sandwich.formDomain (D.K (uncoloured J)) := by
    rwa [← hfield.1]
  obtain ⟨v, hv, hvz⟩ := (hdom q hp J D hmodel.2.1).2 z hz'
  have hform := (hfield.2 z hz (carrierRestriction q J f) hmem).2
  rw [← hvz, ← hR, hkin q hp J D hmodel.2.1 v u hv hul,
    hpot q hp J W hW v u hv hul] at hform
  have he := RESID325.weakEigenvector_labelled (AFD08.fieldOnCell_bounded q W hW) hu v hv
  have hpair := RESID319.restriction_pairing q hp J v.1 f
  rw [hvz] at hpair
  rw [hvz, hR] at hform
  rw [hf] at he
  change (∑ p : Direction J, inner ℂ (v.2 p) (u.2 p)) -
    (∫ X, (particleSum (fieldOnCell W) X : ℂ) * star (v.1 X) * u.1 X
      ∂configLaw (energy q).geometry J) = _ at he
  rw [hform, hpair]
  simpa only [sub_eq_add_neg] using he

end SFLean.Full.W.RESID410

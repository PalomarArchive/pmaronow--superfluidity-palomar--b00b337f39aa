module

public import SFLean.W.RESID319.Maps

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID410
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem labelled_extension_restriction (q : SUPT.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (v : Jet (energy q).geometry J)
    (hv : v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false) :
    labelledExtension q J (labelledRestriction q J v.1) = v.1 := by
  let L := SUPT.length q
  let F := THW003.scalarTransport J L v.1
  let A := Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  have hf := (THW018.scalarCarrier_subset_physicalScalar (energy q).geometry hp.1
    (radius (energy q)) J false (subset_closure ⟨v, hv, rfl⟩)).1
  have hs : ∀ᵐ X ∂(labelledGeometry q J).law, X ∉ A → F X = 0 := by
    have hcoe : F =ᵐ[(labelledGeometry q J).law]
        (fun X => v.1 (OAI.HardSphere.representative J L X)) :=
      Lp.coeFn_compMeasurePreserving v.1 (THW003.representative_preserving J L)
    have hs := (THW003.representative_preserving J L).quasiMeasurePreserving.ae hf
    filter_upwards [hcoe, hs] with X hX hsX hnot
    rw [hX]
    apply hsX
    intro hallowed
    apply hnot
    have h := (RESID319.labelledAllowed_project q J
      (OAI.HardSphere.representative J L X)).mpr hallowed
    change OAI.HardSphere.project J L (OAI.HardSphere.representative J L X) ∈ A at h
    rwa [OAI.HardSphere.project_representative] at h
  let z := Challenge.V2.L2Correspondence.restriction (labelledGeometry q J).law A F
  have hz : labelledExtension q J z = v.1 := by
    change (THW003.scalarTransport J L).symm
      (Challenge.V2.L2Correspondence.zeroExtension (labelledGeometry q J).law A
        (labelledAllowed_measurable q J) z) = v.1
    dsimp only [z]
    exact (congrArg (THW003.scalarTransport J L).symm
      (Challenge.V2.L2Correspondence.zeroExtension_restriction
        (labelledGeometry q J).law A (labelledAllowed_measurable q J) F hs)).trans
      ((THW003.scalarTransport J L).symm_apply_apply v.1)
  change labelledExtension q J ((labelledExtension q J).toContinuousLinearMap.adjoint v.1) = _
  rw [← hz]
  have h := congrArg (fun T : LabelledSpace q J →L[ℂ] LabelledSpace q J => T z)
    (labelledExtension q J).adjoint_comp_self
  exact congrArg (labelledExtension q J) h

theorem restriction_coe_labelled (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (v : Jet (energy q).geometry J)
    (hv : v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false) :
    labelledRestriction q J v.1 =ᵐ[(labelledGeometry q J).law.restrict
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))]
      (fun X => v.1 (OAI.HardSphere.representative J (SUPT.length q) X)) := by
  have hx := labelled_extension_restriction q hp J v hv
  have h := congrArg (THW003.scalarTransport J (SUPT.length q)) hx
  change (THW003.scalarTransport J (SUPT.length q))
    ((THW003.scalarTransport J (SUPT.length q)).symm
      (Challenge.V2.L2Correspondence.zeroExtension (labelledGeometry q J).law
        (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
        (labelledAllowed_measurable q J) (labelledRestriction q J v.1))) = _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have hzero := Challenge.V2.L2Correspondence.zeroExtension_coe (labelledGeometry q J).law
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
      (labelledAllowed_measurable q J) (labelledRestriction q J v.1)
  rw [h] at hzero
  have hzero' : (THW003.scalarTransport J (SUPT.length q) v.1) =ᵐ[
      (labelledGeometry q J).law.restrict
        (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))]
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)).indicator
        (labelledRestriction q J v.1) :=
    hzero.filter_mono (ae_mono Measure.restrict_le_self)
  have hind := indicator_ae_eq_restrict (labelledAllowed_measurable q J)
    (μ := (labelledGeometry q J).law) (f := labelledRestriction q J v.1)
  have htrans : (THW003.scalarTransport J (SUPT.length q) v.1) =ᵐ[
      (labelledGeometry q J).law.restrict
        (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))]
      (fun X => v.1 (OAI.HardSphere.representative J (SUPT.length q) X)) :=
    (Lp.coeFn_compMeasurePreserving v.1
      (THW003.representative_preserving J (SUPT.length q))).filter_mono
        (ae_mono Measure.restrict_le_self)
  exact hind.symm.trans (hzero'.symm.trans htrans)

end SFLean.Full.W.RESID410

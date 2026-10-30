module

public import SFLean.Full.Contrib.RESID319.Model
public import SFLean.W.RESID06.Spectral
public import SFLean.W.THW018.CarrierDensity

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID319
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Contrib.RESID06 SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem labelledAllowed_project (q : SUPT.Job) (J : ℕ) (X : Config J) :
    OAI.HardSphere.project J (SUPT.length q) X ∈
      Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) ↔
    X ∈ allowed (energy q).geometry (radius (energy q)) J univ := by
  rw [labelledAllowed_eq]
  simp [Defs.Paths.allowed, allowed, energy, physicalRegion, distance,
    Defs.Paths.torusDistance, OAI.HardSphere.torusDistance, OAI.HardSphere.project]

theorem native_mem_labelledExtension_range (q : SUPT.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (f : nativeCarrier q J) :
    f.val ∈ Set.range (labelledExtension q J) := by
  let L := SUPT.length q
  let F := THW003.scalarTransport J L f.val
  let A := Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  have hf := (THW018.scalarCarrier_subset_physicalScalar (energy q).geometry hp.1
    (radius (energy q)) J true ((RESID06.mem_nativeCarrier q J f.val).mp f.property)).1
  have hs : ∀ᵐ X ∂(labelledGeometry q J).law, X ∉ A → F X = 0 := by
    have hcoe : F =ᵐ[(labelledGeometry q J).law]
        (fun X => f.val (OAI.HardSphere.representative J L X)) :=
      Lp.coeFn_compMeasurePreserving f.val (THW003.representative_preserving J L)
    have hs := (THW003.representative_preserving J L).quasiMeasurePreserving.ae hf
    filter_upwards [hcoe, hs] with X hX hsX hnot
    rw [hX]
    apply hsX
    intro hallowed
    apply hnot
    have h := (labelledAllowed_project q J
      (OAI.HardSphere.representative J L X)).mpr hallowed
    change OAI.HardSphere.project J L (OAI.HardSphere.representative J L X) ∈ A at h
    rwa [OAI.HardSphere.project_representative] at h
  let z := Challenge.V2.L2Correspondence.restriction (labelledGeometry q J).law A F
  refine ⟨z, ?_⟩
  change (THW003.scalarTransport J L).symm
    (Challenge.V2.L2Correspondence.zeroExtension (labelledGeometry q J).law A
      (labelledAllowed_measurable q J) z) = f.val
  dsimp only [z]
  exact (congrArg (THW003.scalarTransport J L).symm
    (Challenge.V2.L2Correspondence.zeroExtension_restriction
      (labelledGeometry q J).law A (labelledAllowed_measurable q J) F hs)).trans
    ((THW003.scalarTransport J L).symm_apply_apply f.val)

theorem extension_carrierRestriction (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (f : nativeCarrier q J) :
    labelledExtension q J (carrierRestriction q J f) = f.val := by
  obtain ⟨z, hz⟩ := native_mem_labelledExtension_range q hp J f
  change labelledExtension q J ((labelledExtension q J).toContinuousLinearMap.adjoint f.val) = _
  rw [← hz]
  have h := congrArg (fun T : LabelledSpace q J →L[ℂ] LabelledSpace q J => T z)
    (labelledExtension q J).adjoint_comp_self
  exact congrArg (labelledExtension q J) h

theorem restriction_pairing (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (g : Scalar (energy q).geometry J) (f : nativeCarrier q J) :
    inner ℂ (labelledRestriction q J g) (carrierRestriction q J f) =
      inner ℂ g f.val := by
  rw [labelledRestriction, ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ g (labelledExtension q J (carrierRestriction q J f)) = _
  rw [extension_carrierRestriction q hp J f]

theorem labelledGeometry_colorBounds (q : SUPT.Job) (J : ℕ) :
    Thermal.Sandwich.ColorBounds (labelledGeometry q J) := by
  have horiginal : Thermal.Sandwich.originalAllowed (labelledGeometry q J) =
      Defs.Paths.allowed J (SUPT.length q) (radius (energy q)) := by
    ext X
    simp [Thermal.Sandwich.originalAllowed, labelledGeometry, Defs.Paths.allowed]
  refine ⟨fun n => Fin.elim0 n, fun n => Fin.elim0 n, fun n => Fin.elim0 n,
    fun n => Fin.elim0 n, ?_, ?_⟩
  · rw [horiginal]
    exact (PATH013.isOpen_allowed _ _ _).measurableSet
  · intro σ
    have hσ : σ = uncoloured J := by
      funext i
      cases h : σ i with
      | none => rfl
      | some n => exact Fin.elim0 n
    rw [hσ]
    exact labelledAllowed_measurable q J

end SFLean.Full.W.RESID319

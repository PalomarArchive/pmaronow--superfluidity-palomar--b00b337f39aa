module

public import SFLean.Full.Contrib.CC01.Model.Move.AcceptedAbsolute
public import SFLean.Full.Contrib.CC01.Model.Move.AreaSupport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem accepted_nullTargets (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 (seed d (d.standing hd)
      (stateEquiv d.parameters (d.standing hd))).m) :
    let hs := d.standing hd
    let S := SFLean.Full.Torus.canonicalModel (seed d hs (stateEquiv d.parameters hs))
    ∀ᵐ z ∂S.μ.prod S.skelLaw, goodCoordinate d hs z.1 ∧
      S.accepted a (z.2,z.1) {q | ¬goodCoordinate d hs q} = 0 := by
  let hs := d.standing hd
  let e := stateEquiv d.parameters hs
  let S := SFLean.Full.Torus.canonicalModel (seed d hs e)
  let B : Set S.X := {q | ¬goodCoordinate d hs q}
  have hB : MeasurableSet B := (measurableSet_goodCoordinate d hs).compl
  have hz : S.μ B = 0 := by
    exact (ae_iff.mp (seed_goodCoordinate d hs))
  have himage : (S.μ.bind S.averageAccepted) B = 0 := accepted_image_ac hLocal d hd hz
  rw [Measure.bind_apply hB S.averageAccepted.aemeasurable] at himage
  have havg := (lintegral_eq_zero_iff (S.averageAccepted.measurable_coe hB)).mp himage
  have hc : S.ConstructionLaws := (canonical_seed_laws hLocal d hd).2
  have hsprob : IsProbabilityMeasure S.skelLaw := SFLean.Full.W.RTW063.areaLaw_probability d.H
  letI := hsprob
  have hμ : IsProbabilityMeasure S.μ := by
    letI : IsProbabilityMeasure (markedSlab d.parameters) :=
      SFLean.Full.W.LNX034.markedSlab_probability d.parameters hs hd.2.2.2.2.2.2.2.2.2.2
    exact (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  letI := hμ
  have hsection : ∀ᵐ x ∂S.μ, goodCoordinate d hs x ∧
      ∀ᵐ Γ ∂S.skelLaw, S.accepted a (Γ,x) B = 0 := by
    filter_upwards [havg,seed_goodCoordinate d hs] with x hx hgood
    refine ⟨hgood,?_⟩
    change S.averageAccepted x B = 0 at hx
    rw [hc.2.1 x B] at hx
    have hinv : (S.m : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    have hsum := (mul_eq_zero.mp hx).resolve_left hinv
    have hgroup := (Finset.sum_eq_zero_iff.mp hsum) a ha
    rw [SFLean.SkeletonB.SurgeryModel.qGroup,
      SFLean.Variance.completion_glue_mixture_apply S.skelLaw (S.accepted a) x B hB] at hgroup
    exact (lintegral_eq_zero_iff
      ((S.accepted a).measurable_coe hB |>.comp (measurable_id.prodMk measurable_const))).mp hgroup
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · filter_upwards [hsection] with x hx
    filter_upwards [hx.2] with Γ hΓ
    exact ⟨hx.1,hΓ⟩
  · exact ((measurableSet_goodCoordinate d hs).preimage measurable_fst).inter
      (measurableSet_eq_fun
        (((S.accepted a).measurable_coe hB).comp measurable_swap) measurable_const)

end SFLean.Full.Contrib.CC01.Model.Move

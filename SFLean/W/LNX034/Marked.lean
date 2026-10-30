module

public import SFLean.W.LNX034.Allocation
public import SFLean.W.LNX034.Ordinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem ae_bind_of_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (K : A → Measure B) (hK : Measurable K) (P : B → Prop)
    (hP : MeasurableSet {b | P b}) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, P b) :
    ∀ᵐ b ∂μ.bind K, P b := by
  rw [ae_iff]
  change (μ.bind K) {b | P b}ᶜ = 0
  rw [Measure.bind_apply hP.compl hK.aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (h.mono fun _ ha => ae_iff.mp ha)

def ordinaryGood (p : Parameters) (s : SlabSample p) : Prop :=
  s.2.2 ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω ∧
    ∀ i, pathOf p s i 0 = s.1.1 i ∧ pathOf p s i 1 = s.1.2 (s.2.1.val i)

theorem slotPosition_measurable (p : Parameters) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have hm : Measurable (fun z : SFLean.Full.Defs.Paths.PermCode p.N × Cuts p =>
      z.2.2 (z.1.val i)) := measurable_from_prod_countable_right fun σ =>
    (measurable_pi_apply (σ.val i)).comp measurable_snd
  exact hm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)

theorem ordinaryGood_borel (p : Parameters) (hΩ : IsOpen p.Ω) :
    MeasurableSet {s | ordinaryGood p s} := by
  have hB := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    p.N (side p) (r p) p.Ω hΩ).2.measurableSet
  have he : MeasurableSet {s : SlabSample p | ∀ i,
      pathOf p s i 0 = s.1.1 i ∧ pathOf p s i 1 = s.1.2 (s.2.1.val i)} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_eq_fun
      ((ContinuousMap.measurable_eval 0).comp (pathOf_continuous p i).measurable)
      (by fun_prop)).inter (measurableSet_eq_fun
      ((ContinuousMap.measurable_eval 1).comp (pathOf_continuous p i).measurable)
      (slotPosition_measurable p i))
  exact (hB.preimage (measurable_snd.comp measurable_snd)).inter he

theorem selected_borel (p : Parameters) (hΩ : IsOpen p.Ω) : MeasurableSet {z | selected p z} := by
  convert ((ordinaryGood_borel p hΩ).preimage measurable_fst).inter (choices_borel p) using 1
  ext z
  simp [ordinaryGood, selected, and_assoc]

theorem rawSlab_good (p : Parameters) (hΩ : IsOpen p.Ω) :
    ∀ᵐ s ∂rawSlab p, ordinaryGood p s := by
  have hB := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    p.N (side p) (r p) p.Ω hΩ).2.measurableSet
  rw [rawSlab, Measure.ae_sum_iff]
  intro π
  apply ae_bind_of_ae _ _
    (by simpa only [slabBridge] using slabTerm_measurable p hΩ (delta p) (rest p) π)
    _ (ordinaryGood_borel p hΩ)
  apply ae_of_all
  intro c
  apply Measure.ae_smul_measure
  have hl : Measurable (fun x : ConfigurationPath p.N =>
      (c,((⟨π,π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode p.N),x))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  apply (ae_map_iff hl.aemeasurable (ordinaryGood_borel p hΩ)).mpr
  have he : ∀ᵐ x ∂SFLean.Full.Defs.Paths.euclideanBridge p.N (delta p) c.1 (fun i => c.2 (π i)),
      x SFLean.Full.Defs.Paths.zeroTime = c.1 ∧
        x SFLean.Full.Defs.Paths.oneTime = (fun i => c.2 (π i)) :=
    Measure.ae_smul_measure
      (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint p.N (delta p) c.1
        (fun i => c.2 (π i))).2 _
  filter_upwards [he.filter_mono (ae_restrict_le (s :=
    SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)), ae_restrict_mem hB]
    with x hx hxB
  exact ⟨hxB, fun i => ⟨congrFun hx.1 i, congrFun hx.2 i⟩⟩

theorem ordinarySlab_good (p : Parameters) (hΩ : IsOpen p.Ω) :
    ∀ᵐ s ∂ordinarySlab p, ordinaryGood p s :=
  Measure.ae_smul_measure (rawSlab_good p hΩ) _

theorem markedKernel_measurable (p : Parameters) :
    Measurable (fun s => (allocationLaw p s).map (fun L => (s,L))) := by
  exact SFLean.Full.W.PATH012.measurable_family_attach (allocationLaw_measurable p)
    (fun s => letI := allocationLaw_probability p s; inferInstance)

theorem markedSlab_probability (p : Parameters) (hs : standing p)
    (hne : (configuration p.Ω p.N (side p) (r p)).Nonempty) :
    IsProbabilityMeasure (markedSlab p) := by
  letI := ordinarySlab_probability p hs hne
  letI := fun s => allocationLaw_probability p s
  constructor
  rw [markedSlab, Measure.bind_apply MeasurableSet.univ (markedKernel_measurable p).aemeasurable]
  simp only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    preimage_univ, measure_univ, lintegral_const, mul_one]

theorem markedSlab_selected (p : Parameters) (hΩ : IsOpen p.Ω) :
    ∀ᵐ z ∂markedSlab p, selected p z := by
  apply ae_bind_of_ae _ _ (markedKernel_measurable p) _ (selected_borel p hΩ)
  filter_upwards [ordinarySlab_good p hΩ] with s hs
  apply (ae_map_iff measurable_prodMk_left.aemeasurable (selected_borel p hΩ)).mpr
  filter_upwards [allocationLaw_supported p s] with L hL
  exact ⟨hs.1,hs.2,hL⟩

theorem SlabMarginalStatement_holds : SFLean.Full.NCRI.Local.SlabMarginalStatement := by
  intro p hs hne
  refine ⟨ordinarySlab_probability p hs hne, markedSlab_probability p hs hne, ?_,
    markedSlab_selected p hs.1.1⟩
  exact ordinarySlab_path p hs.1.1 hs.2.2.2.2.2.2.2.1

end SFLean.Full.W.LNX034

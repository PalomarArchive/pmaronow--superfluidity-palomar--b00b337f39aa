module

public import SFLean.W.LTX013.AllocationBorel
public import SFLean.W.SLW028.BridgeFacts
public import SFLean.W.SLW033.BridgeFacts

@[expose] public section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] torusBridge euclideanBridge symmetrizedKernel rawSlab
  ordinarySlab side pathOf allocationLaw

theorem measurableSet_validSample (p : SlabParams) :
    MeasurableSet {s | validSample p s} := by
  unfold validSample
  simp only [setOf_and, setOf_forall]
  refine ((SFLean.Full.W.SLW028.measurableSet_survives p.N (side p) (r p)).preimage
    measurable_snd.snd).inter ?_
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp (measurable_pathOf p i))
      ((measurable_pi_apply i).comp measurable_fst.fst)).inter
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp (measurable_pathOf p i))
      (measurable_terminalSlot p i))

theorem measurableSet_listChoice (p : SlabParams) (v : Cell p) :
    MeasurableSet {z : Marked p | z.2 v ∈ listChoices p z.1 v} := by
  have he : {z : Marked p | z.2 v ∈ listChoices p z.1 v} =
      ⋃ b : Cell p → Row p → Bool,
        {z : Marked p | rowFlags p z.1 = b} ∩
          {z : Marked p | z.2 v ∈ flagChoices p b v} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hz
      exact ⟨rowFlags p z.1, rfl, by simpa only [flagChoices_rowFlags] using hz⟩
    · rintro ⟨b, hb, hz⟩
      simpa only [← hb, flagChoices_rowFlags] using hz
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    (measurableSet_eq_fun ((measurable_rowFlags p).comp measurable_fst) measurable_const).inter
      ((flagChoices p b v).measurableSet.preimage
        ((measurable_pi_apply v).comp measurable_snd))

theorem measurableSet_selected (p : SlabParams) : MeasurableSet {z | selected p z} := by
  unfold selected
  simp only [setOf_and, setOf_forall]
  exact ((measurableSet_validSample p).preimage measurable_fst).inter
    (MeasurableSet.iInter (measurableSet_listChoice p))

theorem ae_bind_of_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → Measure B) (hf : AEMeasurable f μ)
    {P : B → Prop} (hP : MeasurableSet {z | P z})
    (h : ∀ᵐ x ∂μ, ∀ᵐ z ∂f x, P z) : ∀ᵐ z ∂μ.bind f, P z := by
  rw [ae_iff, Measure.bind_apply (by simpa only [compl_setOf] using hP.compl) hf]
  simpa only [lintegral_zero] using
    lintegral_congr_ae (h.mono fun x hx => ae_iff.mp hx)

def slabBranch (p : SlabParams) (π : Equiv.Perm (Row p)) (yz : Cuts p) :
    Measure (SlabSample p) :=
  symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 •
    (((torusBridge p.N (side p) (slabDuration p)
      (representative p.N (side p) yz.1)
      (representative p.N (side p) (fun i => yz.2 (π i)))).restrict
        (survives p.N (side p) (r p))).map (fun ω => (yz,(⟨π,π.bijective⟩,ω))))

theorem measurable_slabBranch (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (slabBranch p π) := by
  let B (yz : Cuts p) := (torusBridge p.N (side p) (slabDuration p)
    (representative p.N (side p) yz.1)
    (representative p.N (side p) (fun i => yz.2 (π i)))).restrict
      (survives p.N (side p) (r p))
  have hB : Measurable B := by
    apply SFLean.Full.W.SLW028.measurable_measure_restrict _
      (SFLean.Full.W.SLW028.measurableSet_survives p.N (side p) (r p))
    exact (SFLean.Full.W.SLW028.measurable_torusBridge_family p.N (side p) (slabDuration p)).comp
      (((SFLean.Full.W.SLW028.measurable_representative p.N (side p)).comp measurable_fst).prodMk
        ((SFLean.Full.W.SLW028.measurable_representative p.N (side p)).comp
          (Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp measurable_snd)))
  haveI (yz : Cuts p) : IsFiniteMeasure (B yz) := by
    letI : IsFiniteMeasure (torusBridge p.N (side p) (slabDuration p)
        (representative p.N (side p) yz.1)
        (representative p.N (side p) (fun i => yz.2 (π i)))) :=
      ⟨lt_top_iff_ne_top.mpr (SFLean.Full.W.SLW033.torusBridge_mass_ne_top _ _ _ _ _)⟩
    exact inferInstance
  let A (yz : Cuts p) := (B yz).map
    (fun ω => ((⟨π,π.bijective⟩ : PermCode p.N),ω))
  have hA : Measurable A :=
    (Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp hB
  haveI (yz : Cuts p) : IsFiniteMeasure (A yz) := by dsimp [A]; infer_instance
  have hm : Measurable (fun yz : Cuts p => (A yz).map (fun x => (yz,x))) :=
    SFLean.Full.W.SLW050.measurable_pair_finite A hA id measurable_id
  apply SFLean.Full.W.SLW028.measurable_measure_smul
    ((SFLean.Full.W.PATH024.measurable_symmetrizedKernel
      SFLean.Full.W.PATH024.measurable_euclideanBridge
      SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
      p.N (side p) (r p) (restDuration p)).comp measurable_swap)
  convert hm using 1
  funext yz
  dsimp only [A]
  rw [Measure.map_map (f := fun ω : ConfigurationPath p.N (side p) =>
    ((⟨π,π.bijective⟩ : PermCode p.N),ω)) (g := fun x => (yz,x))
    measurable_prodMk_left (measurable_const.prodMk measurable_id)]
  rfl

theorem slabBranch_valid (p : SlabParams) (π : Equiv.Perm (Row p)) (yz : Cuts p) :
    ∀ᵐ s ∂slabBranch p π yz, validSample p s := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff (measurable_const.prodMk (measurable_const.prodMk measurable_id)).aemeasurable
    (measurableSet_validSample p)).2
  filter_upwards [ae_restrict_mem (SFLean.Full.W.SLW028.measurableSet_survives p.N (side p) (r p)),
    ae_restrict_of_ae (SFLean.Full.W.SLW028.torusBridge_endpoints p.N (side p) (slabDuration p)
      (representative p.N (side p) yz.1)
      (representative p.N (side p) (fun i => yz.2 (π i))))] with ω hω he
  refine ⟨hω, fun i => ?_⟩
  simpa only [pathOf, particlePath, ContinuousMap.coe_mk, id_eq,
    SFLean.Full.W.SLW028.project_representative] using
      And.intro (congrFun he.1 i) (congrFun he.2 i)

theorem ordinarySlab_valid (p : SlabParams) :
    ∀ᵐ s ∂ordinarySlab p, validSample p s := by
  unfold ordinarySlab rawSlab
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.2
  intro π
  apply ae_bind_of_ae _ _ (measurable_slabBranch p π).aemeasurable
    (measurableSet_validSample p)
  exact ae_of_all _ (slabBranch_valid p π)

theorem markedSlab_selected (p : SlabParams) :
    ∀ᵐ z ∂markedSlab p, selected p z := by
  apply ae_bind_of_ae _ _ (measurable_marking p).aemeasurable (measurableSet_selected p)
  filter_upwards [ordinarySlab_valid p] with s hs
  apply (ae_map_iff measurable_prodMk_left.aemeasurable (measurableSet_selected p)).2
  filter_upwards [allocationLaw_supported p s] with L hL
  exact ⟨hs,hL⟩

end SFLean.Full.W.LTX013

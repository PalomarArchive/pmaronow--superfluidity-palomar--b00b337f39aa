module

public import SFLean.Full.Contrib.CC01.Model.Move.RefreshBorel
public import SFLean.W.LNX003.Container

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem measurableSet_pathArea : MeasurableSet {w : Path |
    ∃ A : R3, Tendsto (fun n => SFLean.Full.Defs.Paths.singleLeftSum n 0 w) atTop (𝓝 A)} := by
  apply measurableSet_exists_tendsto
  intro n
  apply Continuous.measurable
  unfold SFLean.Full.Defs.Paths.singleLeftSum SFLean.Full.Defs.Paths.cross3
  simp only [cross_apply]
  fun_prop

theorem measurableSet_hasArea (N : ℕ) : MeasurableSet {w : ConfigurationPath N | hasArea w} := by
  change MeasurableSet {w : ConfigurationPath N | ∀ i : Fin N,
    ∃ A : R3, Tendsto (fun n => SFLean.Full.Defs.Paths.singleLeftSum n 0 (particle w i))
      atTop (𝓝 A)}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_pathArea.preimage
    (SFLean.Full.W.LNX052.continuous_particle i).measurable

theorem euclideanBridge_hasArea (N : ℕ) (δ : Duration) (X Y : Fin N → R3) :
    ∀ᵐ w ∂SFLean.Full.Defs.Paths.euclideanBridge N δ X Y, hasArea w := by
  apply Measure.ae_smul_measure
  apply ae_all_iff.mpr
  intro i
  change ∀ᵐ w ∂SFLean.Full.Defs.Paths.normalizedEuclideanBridge N δ X Y,
    ∃ A, Tendsto (fun n => SFLean.Full.Defs.Paths.singleLeftSum n 0
      (SFLean.Full.Defs.Paths.containerParticlePath N w i)) atTop (𝓝 A)
  apply SFLean.Full.W.PATH006.particle_ae N δ X Y i
    (fun w => ∃ A, Tendsto (fun n => SFLean.Full.Defs.Paths.singleLeftSum n 0 w) atTop (𝓝 A))
  have h := (SFLean.Full.W.LNX003.area_convergence
    SFLean.Full.W.LNX003.area_borel SFLean.Full.W.LNX003.area_midpoint
    SFLean.Full.W.LNX003.area_increment SFLean.Full.W.LNX003.area_increment_bound
    δ (X i) (Y i) 0).1
  exact h.mono fun w hw => ⟨_,hw⟩

theorem ordinarySlab_hasArea (p : Parameters) (hΩ : IsOpen p.Ω) :
    ∀ᵐ s ∂ordinarySlab p, hasArea s.2.2 := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro π
  apply SFLean.Full.W.LNX034.ae_bind_of_ae _ _
    (SFLean.Full.W.LNX034.slabTerm_measurable p hΩ (delta p) (rest p) π) _
    ((measurableSet_hasArea p.N).preimage measurable_snd.snd)
  apply Filter.Eventually.of_forall
  intro yz
  apply Measure.ae_smul_measure
  apply (ae_map_iff
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)).aemeasurable
    ((measurableSet_hasArea p.N).preimage measurable_snd.snd)).2
  exact ae_restrict_of_ae (euclideanBridge_hasArea p.N (delta p) yz.1 (fun i => yz.2 (π i)))

theorem markedSlab_hasArea (p : Parameters) (hΩ : IsOpen p.Ω) :
    ∀ᵐ z ∂markedSlab p, hasArea z.1.2.2 := by
  have h := ordinarySlab_hasArea p hΩ
  rw [← markedSlab_first p] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

def goodCoordinate (d : Context) (hs : standing d.parameters)
    (q : Concrete.Coordinates d.parameters) : Prop :=
  selected d.parameters ((stateEquiv d.parameters hs).symm q) ∧
    hasArea (Concrete.project d (stateEquiv d.parameters hs) q)

theorem measurableSet_goodCoordinate (d : Context) (hs : standing d.parameters) :
    MeasurableSet {q | goodCoordinate d hs q} :=
  ((SFLean.Full.W.LNX035.selected_borel d.parameters hs.1.1).preimage
      (stateEquiv d.parameters hs).symm.measurable).inter
    ((measurableSet_hasArea d.count).preimage
      (measurable_project d (stateEquiv d.parameters hs)))

theorem seed_goodCoordinate (d : Context) (hs : standing d.parameters) :
    ∀ᵐ q ∂(seed d hs (stateEquiv d.parameters hs)).μ, goodCoordinate d hs q := by
  change ∀ᵐ q ∂(markedSlab d.parameters).map (stateEquiv d.parameters hs), goodCoordinate d hs q
  apply (ae_map_iff (stateEquiv d.parameters hs).measurable.aemeasurable
    (measurableSet_goodCoordinate d hs)).2
  filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected d.parameters hs.1.1,
    markedSlab_hasArea d.parameters hs.1.1] with z hz ha
  simpa only [goodCoordinate,Concrete.project,MeasurableEquiv.symm_apply_apply] using And.intro hz ha

end SFLean.Full.Contrib.CC01.Model.Move

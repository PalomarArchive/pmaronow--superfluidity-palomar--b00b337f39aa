module

public import SFLean.W.SLW041.Trace
public import SFLean.W.PATH030.TorusBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW041
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge rawSlab

theorem rawSlab_apply {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β : Duration) (c : Config N X × Config N X)
    (w : Set (Slab N X)) (hw : MeasurableSet w) :
    rawSlab G β c w = (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
      G.bridge β c.1 (fun i => c.2 (π i))
        ((fun x => ((⟨π, π.bijective⟩ : PermCode N), x)) ⁻¹' w ∩ G.survival) := by
  classical
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply_of_countable, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hm : Measurable (fun x : SlabPath N X => ((⟨π, π.bijective⟩ : PermCode N), x)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm hw, Measure.restrict_apply (hm hw)]

theorem measurable_rawSlab {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β : Duration) (hs : MeasurableSet G.survival)
    (hb : Measurable (fun c : Config N X × Config N X => G.bridge β c.1 c.2)) :
    Measurable (rawSlab G β) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro w hw
  simp_rw [rawSlab_apply G β _ w hw]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have ht : Measurable (fun x : SlabPath N X => ((⟨π, π.bijective⟩ : PermCode N), x)) :=
    measurable_const.prodMk measurable_id
  have he : Measurable (fun c : Config N X × Config N X => (c.1, fun i => c.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp measurable_snd)
  exact (Measure.measurable_coe ((ht hw).inter hs)).comp (hb.comp he)

theorem measurable_torus_rawSlab (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (rawSlab (torusGas N L a) β) := by
  apply measurable_rawSlab
  · exact (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  · exact (SFLean.Full.W.PATH024.measurable_torusBridge
      SFLean.Full.W.PATH024.measurable_euclideanBridge N L β).comp
      (((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_fst).prodMk
        ((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_snd))

theorem measurable_container_rawSlab (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (hΩ : IsOpen Ω) (β : Duration) :
    Measurable (rawSlab (containerGas N L a Ω x₀) β) :=
  measurable_rawSlab _ β
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N β)

theorem torus_rawSlab_project (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X : Start N) (w : Set (Sample N L)) (hw : MeasurableSet w) :
    rawSlab (torusGas N L a) β
      (projectConfiguration N L X, projectConfiguration N L X) w =
    (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
      SFLean.Full.W.PATH030.permutationKernel N L β π X
        (w ∩ {s | s.2 ∈ survives N L a}) := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  have hE : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} := hs.preimage measurable_snd
  rw [rawSlab_apply _ _ _ _ hw]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have ht : Measurable (fun x : ConfigurationPath N L =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
  change torusBridge N L β (representative N L (projectConfiguration N L X))
      (representative N L (fun i => projectConfiguration N L X (π i))) _ = _
  have hr : torusBridge N L β (representative N L (projectConfiguration N L X))
      (representative N L (fun i => projectConfiguration N L X (π i))) =
      torusBridge N L β X (fun i => X (π i)) :=
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds N L β _ _ X
      (fun i => X (π i)) (SFLean.Full.W.PATH024.project_representative N L _)
      (SFLean.Full.W.PATH024.project_representative N L _)
  rw [hr]
  rw [SFLean.Full.W.PATH030.permutationKernel,
    Measure.map_apply ht (hw.inter hE)]
  rfl

theorem torus_rawSlab_zero_outside (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X : Start N) (hX : projectConfiguration N L X ∉ allowed N L a) :
    rawSlab (torusGas N L a) β
      (projectConfiguration N L X, projectConfiguration N L X) = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [torus_rawSlab_project N L a β X univ MeasurableSet.univ]
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  have hE : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} := hs.preimage measurable_snd
  suffices hz : ∀ π : Equiv.Perm (Fin N), SFLean.Full.W.PATH030.permutationKernel N L β π X
      (univ ∩ {s | s.2 ∈ survives N L a}) = 0 by
    simp only [hz, Finset.sum_const_zero, mul_zero]
  intro π
  have ht : Measurable (fun x : ConfigurationPath N L =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
  rw [univ_inter, SFLean.Full.W.PATH030.permutationKernel,
    Measure.map_apply ht hE]
  exact SFLean.Full.W.PATH024.torusBridge_zero_outside
    OAIBridge.euclidean_endpoint SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    N L a β X _ hX

theorem torus_raw_loop (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    rawBose N L a β = (cutMeasure (torusGas N L a)).bind
      (fun Y => rawSlab (torusGas N L a) β (Y,Y)) := by
  classical
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  have hE : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} := hs.preimage measurable_snd
  have ha := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).1.measurableSet
  have hd : Measurable (fun Y : Configuration N L => rawSlab (torusGas N L a) β (Y,Y)) :=
    (measurable_torus_rawSlab N L a β).comp (measurable_id.prodMk measurable_id)
  have hp := (SFLean.Full.W.PATH024.continuous_projectConfiguration N L).measurable
  ext w hw
  have hf : Measurable (fun Y : Configuration N L => rawSlab (torusGas N L a) β (Y,Y) w) :=
    (Measure.measurable_coe hw).comp hd
  rw [Measure.bind_apply hw hd.aemeasurable]
  change _ = ∫⁻ Y in allowed N L a, rawSlab (torusGas N L a) β (Y,Y) w ∂torusLebesgue N L
  rw [torusLebesgue, setLIntegral_map ha hf hp]
  rw [setLIntegral_eq_of_support_subset (show Function.support
    (fun X : Start N => rawSlab (torusGas N L a) β
      (projectConfiguration N L X, projectConfiguration N L X) w) ⊆
      projectConfiguration N L ⁻¹' allowed N L a from by
        intro X hX
        by_contra hnot
        apply hX
        change rawSlab (torusGas N L a) β
          (projectConfiguration N L X, projectConfiguration N L X) w = 0
        exact congrArg (fun μ : Measure (Sample N L) => μ w)
          (torus_rawSlab_zero_outside N L a β X hnot))]
  simp_rw [torus_rawSlab_project N L a β _ w hw]
  have hm (π : Equiv.Perm (Fin N)) : Measurable (fun X : Start N =>
      SFLean.Full.W.PATH030.permutationKernel N L β π X
        (w ∩ {s | s.2 ∈ survives N L a})) :=
    (Measure.measurable_coe (hw.inter hE)).comp
      (SFLean.Full.W.PATH030.measurable_permutationKernel N L β π)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hm π),
    lintegral_finsetSum _ (fun π _ => hm π)]
  unfold rawBose
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hw,
    Measure.sum_apply_of_countable, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [SFLean.Full.W.PATH030.sector_sum_bind,
    Measure.bind_apply (hw.inter hE)
      (SFLean.Full.W.PATH030.measurable_permutationKernel N L β π).aemeasurable]

theorem container_raw_loop (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (hΩ : IsOpen Ω) (β : Duration) :
    rawContainerBose N L a Ω β = (cutMeasure (containerGas N L a Ω x₀)).bind
      (fun Y => rawSlab (containerGas N L a Ω x₀) β (Y,Y)) := by
  classical
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  have hE : MeasurableSet {s : ContainerSample N | s.2 ∈ containerSurvives N L a Ω} :=
    hs.preimage measurable_snd
  have hd : Measurable (fun Y : Start N => rawSlab (containerGas N L a Ω x₀) β (Y,Y)) :=
    (measurable_container_rawSlab N L a Ω x₀ hΩ β).comp (measurable_id.prodMk measurable_id)
  ext w hw
  rw [Measure.bind_apply hw hd.aemeasurable]
  simp_rw [rawSlab_apply _ _ _ w hw]
  have hm (π : Equiv.Perm (Fin N)) : Measurable (fun Y : Start N =>
      euclideanBridge N β Y (fun i => Y (π i))
        ((fun x => ((⟨π, π.bijective⟩ : PermCode N), x)) ⁻¹' w ∩ containerSurvives N L a Ω)) := by
    have ht : Measurable (fun x : ContainerPath N =>
        ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
    exact (Measure.measurable_coe ((ht hw).inter hs)).comp
      ((SFLean.Full.W.PATH024.measurable_euclideanBridge N β).comp
        (measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))))
  change _ = ∫⁻ Y in containerAllowed N L a Ω, (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), euclideanBridge N β Y (fun i => Y (π i))
      ((fun x => ((⟨π, π.bijective⟩ : PermCode N), x)) ⁻¹' w ∩ containerSurvives N L a Ω)
      ∂configurationLebesgue N
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hm π),
    lintegral_finsetSum _ (fun π _ => hm π)]
  unfold rawContainerBose
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hw,
    Measure.sum_apply_of_countable, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have ht : Measurable (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
  rw [containerSectorLaw, Measure.bind_apply (hw.inter hE)
    (SFLean.Full.W.PATH005.measurable_container_kernel N β π).aemeasurable]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply ht (hw.inter hE)]
  rfl

theorem BoseBridgeFormulaStatement_holds : SFLean.Full.Slabs.BoseBridgeFormulaStatement := by
  constructor
  · intro N L a _ β
    change (partition N L a β)⁻¹ • rawBose N L a β = _
    rw [torus_raw_loop]
    rfl
  · intro N L a Ω x₀ hs β
    change (containerPartition N L a Ω β)⁻¹ • rawContainerBose N L a Ω β = _
    rw [container_raw_loop N L a Ω x₀ hs.2.2.1 β]
    rfl

end SFLean.Full.W.SLW041

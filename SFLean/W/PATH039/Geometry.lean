module

public import SFLean.Full.Winding.ShearNodes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH039
open SFLean.Full.Defs.Paths SFLean.Full.Winding
set_option maxHeartbeats 1000000

theorem continuous_projectConfiguration (N : ℕ) (L : Length) :
    Continuous (projectConfiguration N L) := by
  unfold projectConfiguration project
  fun_prop

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  exact (continuous_projectConfiguration N L).comp (by fun_prop)

theorem measurable_representative (N : ℕ) (L : Length) :
    Measurable (representative N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco L.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  funext i c
  exact AddCircle.coe_equivIco

theorem project_permuted_shift (N : ℕ) (L : Length) (X : Start N)
    (π : Equiv.Perm (Fin N)) (v : R3) :
    projectConfiguration N L (fun i => X (π i) - v) =
      fun i => translate N L (-v) (projectConfiguration N L X) (π i) := by
  funext i c
  simp [projectConfiguration, project, translate, sub_eq_add_neg]

theorem measurable_liftedEndpoint (N : ℕ) (L : Length) (k : Sector N) :
    Measurable (fun Y : Start N => liftedEndpoint N L Y k) := by
  exact (show Continuous (fun Y : Start N => liftedEndpoint N L Y k) by
    unfold liftedEndpoint; fun_prop).measurable

theorem measurable_bridge_survival (hjoint : EuclideanKernelMeasurableStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun p : Start N × Start N =>
      ((euclideanBridge N β p.1 p.2).map (projectedPath N L)) (survives N L a)) := by
  have hp := (continuous_projectedPath N L).measurable
  have hs := (hdom.1 N L a).2.measurableSet
  simp only [Measure.map_apply hp hs]
  exact (Measure.measurable_coe (hp hs)).comp (hjoint N β)

theorem measurable_torus_survival (hjoint : EuclideanKernelMeasurableStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun p : Start N × Start N =>
      torusBridge N L β p.1 p.2 (survives N L a)) := by
  simp only [torusBridge, Measure.sum_apply _ (hdom.1 N L a).2.measurableSet]
  apply Measurable.tsum
  intro k
  have hm : Measurable (fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) :=
    measurable_fst.prodMk ((measurable_liftedEndpoint N L k).comp measurable_snd)
  exact Measurable.comp (g := fun p : Start N × Start N =>
    ((euclideanBridge N β p.1 p.2).map (projectedPath N L)) (survives N L a))
    (f := fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k))
    (measurable_bridge_survival hjoint hdom N L a β) hm

theorem measurable_overlap_integrand (hjoint : EuclideanKernelMeasurableStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (v : R3) :
    Measurable (fun X : Configuration N L =>
      symmetrizedKernel N L a β X (translate N L (-v) X)) := by
  unfold symmetrizedKernel killedKernel
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have hπ : Measurable (fun X : Configuration N L =>
      fun i => translate N L (-v) X (π i)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro c
    exact (show Measurable (fun X : Configuration N L => X (π i) c) from
      (measurable_pi_apply c).comp (measurable_pi_apply (π i))).add measurable_const
  have hm : Measurable (fun X : Configuration N L =>
      (representative N L X,
        representative N L (fun i => translate N L (-v) X (π i)))) :=
    (measurable_representative N L).prodMk ((measurable_representative N L).comp hπ)
  exact Measurable.comp (g := fun p : Start N × Start N =>
    torusBridge N L β p.1 p.2 (survives N L a))
    (f := fun X : Configuration N L => (representative N L X,
      representative N L (fun i => translate N L (-v) X (π i))))
    (measurable_torus_survival hjoint hdom N L a β) hm

theorem killedKernel_from_representatives (hrep : BridgeRepresentativeStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Start N) :
    killedKernel N L a β (projectConfiguration N L X) (projectConfiguration N L Y) =
      torusBridge N L β X Y (survives N L a) := by
  unfold killedKernel
  rw [hrep N L β _ _ X Y
    (project_representative N L _) (project_representative N L _)]

theorem projected_survival_zero (hend : EuclideanEndpointStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (X Y : Start N)
    (hX : projectConfiguration N L X ∉ allowed N L a) :
    ((euclideanBridge N β X Y).map (projectedPath N L)) (survives N L a) = 0 := by
  rw [Measure.map_apply (continuous_projectedPath N L).measurable
    (hdom.1 N L a).2.measurableSet]
  apply measure_mono_null (t := {x : ContainerPath N | x zeroTime ≠ X})
  · intro x hx hstart
    apply hX
    have h := hx zeroTime
    change projectConfiguration N L (x zeroTime) ∈ allowed N L a at h
    simpa only [hstart] using h
  · rw [euclideanBridge, Measure.smul_apply, smul_eq_mul]
    have he := (hend N β X Y).2.mono fun x hx => hx.1
    have hz : normalizedEuclideanBridge N β X Y {x | x zeroTime ≠ X} = 0 := by
      simpa only [ae_iff] using he
    rw [hz, mul_zero]

theorem torus_survival_zero (hend : EuclideanEndpointStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (X Y : Start N)
    (hX : projectConfiguration N L X ∉ allowed N L a) :
    torusBridge N L β X Y (survives N L a) = 0 := by
  simp only [torusBridge, Measure.sum_apply _ (hdom.1 N L a).2.measurableSet,
    projected_survival_zero hend hdom N L a β X _ hX, tsum_zero]

theorem overlap_integrand_zero (hend : EuclideanEndpointStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) (v : R3) (X : Configuration N L) (hX : X ∉ allowed N L a) :
    symmetrizedKernel N L a β X (translate N L (-v) X) = 0 := by
  unfold symmetrizedKernel killedKernel
  have hz : projectConfiguration N L (representative N L X) ∉ allowed N L a := by
    simpa only [project_representative] using hX
  simp only [torus_survival_zero hend hdom N L a β _ _ hz, Finset.sum_const_zero, mul_zero]

theorem overlap_lift_integral (hjoint : EuclideanKernelMeasurableStatement)
    (hend : EuclideanEndpointStatement) (hdom : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (v : R3) :
    overlap N L a β v = ∫⁻ X, symmetrizedKernel N L a β
      (projectConfiguration N L X) (translate N L (-v) (projectConfiguration N L X))
      ∂startLaw N L := by
  have : BorelSpace (Configuration N L) :=
    @Pi.borelSpace (Fin N) (fun _ => Torus L) _ _ _ _ _
  unfold overlap
  rw [← lintegral_indicator (hdom.1 N L a).1.measurableSet]
  have he : (allowed N L a).indicator
      (fun X => symmetrizedKernel N L a β X (translate N L (-v) X)) =
      fun X => symmetrizedKernel N L a β X (translate N L (-v) X) := by
    funext X
    by_cases hX : X ∈ allowed N L a
    · exact Set.indicator_of_mem hX _
    · rw [Set.indicator_of_notMem hX, overlap_integrand_zero hend hdom N L a β v X hX]
  rw [he, torusLebesgue]
  exact lintegral_map (measurable_overlap_integrand hjoint hdom N L a β v)
    (continuous_projectConfiguration N L).measurable

end SFLean.Full.W.PATH039

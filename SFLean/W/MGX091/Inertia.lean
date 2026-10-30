module

public import SFLean.Full.Magnetic.ResponseNodes
public import SFLean.W.MGX091.LoopMarginal

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.MGX091
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem position_startAmbient {N : ℕ} (X : Paths.Start N) (k : Fin N) :
    Operators.position (startAmbient X) k = X k := by
  ext c
  rfl

theorem startAmbient_ambientStart {N : ℕ} (X : Operators.Ambient N) :
    startAmbient (ambientStart X) = X := by
  ext d
  rfl

theorem continuous_startAmbient (N : ℕ) : Continuous (startAmbient (N := N)) := by
  unfold startAmbient
  fun_prop

theorem continuous_ambientStart (N : ℕ) : Continuous (ambientStart (N := N)) := by
  unfold ambientStart Operators.position
  fun_prop

theorem continuous_inertia {N : ℕ} (center : R3) (i j : Fin 3) :
    Continuous (fun X : Operators.Ambient N => inertiaDensity center X i j) := by
  unfold inertiaDensity Operators.position
  fun_prop

theorem start_domain (g : Gas) (X : Paths.Start g.N) :
    startAmbient X ∈ Operators.containerAllowed g.N (container g) g.exclusion ↔
      X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  simp only [Operators.containerAllowed, Paths.containerAllowed, mem_setOf_eq,
    position_startAmbient, container, Operators.dilate, Paths.dilatedContainer, dist_eq_norm]

theorem ambient_domain (g : Gas) (X : Operators.Ambient g.N) :
    X ∈ Operators.containerAllowed g.N (container g) g.exclusion ↔
      ambientStart X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  simpa only [startAmbient_ambientStart] using start_domain g (ambientStart X)

theorem measurable_ambient_domain (g : Gas) (hg : ValidGas g) :
    MeasurableSet (Operators.containerAllowed g.N (container g) g.exclusion) := by
  have he : Operators.containerAllowed g.N (container g) g.exclusion =
      ambientStart ⁻¹' Paths.containerAllowed g.N g.L g.exclusion g.shape :=
    Set.ext (ambient_domain g)
  rw [he]
  have hD := SFLean.Full.W.PATH013.isOpen_containerAllowed
    g.N g.L g.exclusion g.shape hg.2.2.1
  exact hD.measurableSet.preimage (continuous_ambientStart g.N).measurable

theorem inertia_permutation {N : ℕ} (center : R3) (i j : Fin 3)
    (π : Equiv.Perm (Fin N)) (X : Operators.Ambient N) :
    inertiaDensity center (Operators.ambientPermute π X) i j = inertiaDensity center X i j := by
  have hp (k : Fin N) : Operators.position (Operators.ambientPermute π X) k =
      Operators.position X (π k) := by
    ext c
    rfl
  unfold inertiaDensity
  simp_rw [hp]
  congr 1
  exact Equiv.sum_comp π (fun k =>
    ‖Operators.position X k - center‖ ^ 2 * (if i = j then 1 else 0) -
      (Operators.position X k - center) i * (Operators.position X k - center) j)

theorem inertia_bound (g : Gas) (hg : ValidGas g) (center : R3) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape,
      |inertiaDensity center (startAmbient X) i j| ≤ C := by
  have hb := SFLean.Full.W.PATH005.container_allowed_bounded
    g.N g.L g.exclusion g.shape hg.2.2.2.1
  have hc := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hf := (continuous_inertia (N := g.N) center i j).comp (continuous_startAmbient g.N)
  obtain ⟨C, hC⟩ := (hc.image hf).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro X hX
  have hCX : |inertiaDensity center (startAmbient X) i j| ≤ C := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using hC _ ⟨X, subset_closure hX, rfl⟩
  exact hCX.trans (le_max_left _ _)

def inertiaObservable (g : Gas) (center : R3) (i j : Fin 3) : Operators.Ambient g.N → ℝ :=
  (Operators.containerAllowed g.N (container g) g.exclusion).indicator
    (fun X => inertiaDensity center X i j)

theorem measurable_inertiaObservable (g : Gas) (hg : ValidGas g)
    (center : R3) (i j : Fin 3) : Measurable (inertiaObservable g center i j) := by
  exact (continuous_inertia center i j).measurable.indicator (measurable_ambient_domain g hg)

theorem bounded_inertiaObservable (g : Gas) (hg : ValidGas g)
    (center : R3) (i j : Fin 3) :
    ∃ C : ℝ, ∀ X, |inertiaObservable g center i j X| ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := inertia_bound g hg center i j
  refine ⟨C, fun X => ?_⟩
  by_cases hX : X ∈ Operators.containerAllowed g.N (container g) g.exclusion
  · rw [inertiaObservable, indicator_of_mem hX]
    simpa only [startAmbient_ambientStart] using hbound (ambientStart X) ((ambient_domain g X).mp hX)
  · simp only [inertiaObservable, indicator_of_notMem hX, abs_zero]
    exact hC

theorem inertiaObservable_permutation (g : Gas) (center : R3) (i j : Fin 3)
    (π : Equiv.Perm (Fin g.N)) (X : Operators.Ambient g.N) :
    inertiaObservable g center i j (Operators.ambientPermute π X) =
      inertiaObservable g center i j X := by
  classical
  have hD : Operators.ambientPermute π X ∈
      Operators.containerAllowed g.N (container g) g.exclusion ↔
      X ∈ Operators.containerAllowed g.N (container g) g.exclusion := by
    rw [ambient_domain, ambient_domain]
    exact Set.ext_iff.mp
      (SFLean.Full.W.SLW041.containerAllowed_permutation_preimage
        g.N g.L g.exclusion g.shape π) (ambientStart X)
  by_cases hX : X ∈ Operators.containerAllowed g.N (container g) g.exclusion
  · simp only [inertiaObservable, indicator_of_mem hX, indicator_of_mem (hD.mpr hX)]
    exact inertia_permutation center i j π X
  · simp only [inertiaObservable, indicator_of_notMem hX, indicator_of_notMem (mt hD.mp hX)]

theorem probability_gasLaw (hzero : N21ZeroPartitionStatement) (htrace : ContainerTraceStatement)
    (g : Gas) (hg : ValidGas g) : IsProbabilityMeasure (gasLaw g) := by
  have hz := hzero htrace g hg 0
  have hp : PositivePartition
      (Paths.containerPartition g.N g.L g.exclusion g.shape (beta g)) :=
    hz.2.1 ▸ hz.1
  unfold gasLaw Paths.containerBose
  constructor
  change (Paths.containerPartition g.N g.L g.exclusion g.shape (beta g))⁻¹ *
    Paths.containerPartition g.N g.L g.exclusion g.shape (beta g) = 1
  exact ENNReal.inv_mul_cancel hp.1 hp.2

theorem integrable_inertia (g : Gas) (hg : ValidGas g) (center : R3)
    (i j : Fin 3) [IsFiniteMeasure (gasLaw g)] (t : Paths.Time) :
    Integrable (fun s => inertiaDensity center (startAmbient (s.2 t)) i j) (gasLaw g) := by
  obtain ⟨C, _, hC⟩ := inertia_bound g hg center i j
  have hm : Measurable (fun s : Paths.ContainerSample g.N =>
      inertiaDensity center (startAmbient (s.2 t)) i j) :=
    ((continuous_inertia center i j).comp (continuous_startAmbient g.N)).measurable.comp
      ((ContinuousMap.measurable_eval t).comp measurable_snd)
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_survives g.N g.L g.exclusion g.shape hg.2.2.1 (beta g)] with s hs
  exact hC _ (hs t)

theorem endpoint_inertia (g : Gas) (center : R3) (i j : Fin 3) :
    (fun s => inertiaDensity center (startAmbient (s.2 Paths.oneTime)) i j) =ᵐ[gasLaw g]
      (fun s => inertiaDensity center (startAmbient (s.2 Paths.zeroTime)) i j) := by
  filter_upwards [ae_closed g.N g.L g.exclusion g.shape (beta g)] with s hs
  let π : Equiv.Perm (Fin g.N) := Equiv.ofBijective s.1.val s.1.property
  have he : startAmbient (s.2 Paths.oneTime) =
      Operators.ambientPermute π (startAmbient (s.2 Paths.zeroTime)) := by
    ext d
    exact congrArg (fun z : R3 => z d.2) (hs d.1)
  rw [he, inertia_permutation]

end SFLean.Full.W.MGX091

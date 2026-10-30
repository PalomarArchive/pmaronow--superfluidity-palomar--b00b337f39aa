module

public import SFLean.W.HFKA.Weights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.HFKA

open SFLean.Full.Contrib.BHYP

theorem measurable_pathWeight {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (G : Set X) (hG : IsOpen G) (V : X → ℝ) (hV : Measurable V)
    (_M : ℝ) (_hbound : ∀ x, |V x| ≤ _M) (t : Defs.Paths.Duration) :
    Measurable (fun p : C(Defs.Paths.Time, X) => pathWeight G V t p) := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨timeLaw_mass⟩
  have hS : MeasurableSet {p : C(Defs.Paths.Time, X) | ∀ s, p s ∈ G} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset hG).measurableSet
  have hJ : Measurable (fun z : C(Defs.Paths.Time, X) × Defs.Paths.Time => V (z.1 z.2)) :=
    hV.comp (by fun_prop : Continuous (fun z : C(Defs.Paths.Time, X) × Defs.Paths.Time =>
      z.1 z.2)).measurable
  have hI : Measurable (fun p : C(Defs.Paths.Time, X) =>
      ∫ s, V (p s) ∂Fix2.OP.timeLaw) := hJ.stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite hS ((measurable_const.mul hI).exp) measurable_const

def euclideanBridgePath (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (noise : ι → Defs.Paths.Noise) : C(Defs.Paths.Time, Euclidean ι) :=
  ⟨bridgePoint ι κ t x y noise, by unfold bridgePoint; fun_prop⟩

theorem measurable_euclideanBridgePath (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    Measurable (euclideanBridgePath ι κ t x y) := by
  let F (b : ι → C(Defs.Paths.Time, ℝ)) : C(Defs.Paths.Time, Euclidean ι) :=
    ⟨fun s => WithLp.toLp 2 (fun i => x i + s.val*(y i-x i) +
      Real.sqrt (2*κ i*t.val)*b i s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (ι → C(Defs.Paths.Time, ℝ)) × Defs.Paths.Time =>
      WithLp.toLp 2 (fun i => x i + z.2.val*(y i-x i) +
        Real.sqrt (2*κ i*t.val)*z.1 i z.2))
    fun_prop
  exact hF.measurable.comp (Measurable.of_eval fun i =>
    Defs.Paths.measurable_bridge.comp (measurable_pi_apply i))

def periodicBridgePath (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (noise : ι → Defs.Paths.Noise) : C(Defs.Paths.Time, Periodic ι L) :=
  ⟨fun s => periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i), by
    unfold periodicProject bridgePoint
    fun_prop⟩

theorem measurable_periodicBridgePath (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    Measurable (periodicBridgePath ι L κ t x y) := by
  let F (p : C(Defs.Paths.Time, Euclidean ι)) : C(Defs.Paths.Time, Periodic ι L) :=
    ⟨fun s => periodicProject ι L (fun i => p s i), by unfold periodicProject; fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : C(Defs.Paths.Time, Euclidean ι) × Defs.Paths.Time =>
      fun i => ((z.1 z.2 i : ℝ) : AddCircle L.val))
    fun_prop
  exact hF.measurable.comp (measurable_euclideanBridgePath ι κ t x y)

theorem bridgeWeight_integrable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Set X) (hG : IsOpen G) (V : X → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Ω → C(Defs.Paths.Time, X)) (hp : Measurable p) :
    Integrable (fun ω => pathWeight G V t (p ω)) μ := by
  apply (integrable_const (Real.exp (M*t.val))).mono'
    ((measurable_pathWeight G hG V hV M hbound t).comp hp).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  change ‖pathWeight G V t (p ω)‖ ≤ Real.exp (M*t.val)
  rw [Real.norm_eq_abs, abs_of_nonneg (pathWeight_nonneg G V t (p ω))]
  exact pathWeight_le_exp G V M hbound t (p ω)
    (timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable)

theorem bridgeWeight_integral_le {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Set X) (hG : IsOpen G) (V : X → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Ω → C(Defs.Paths.Time, X)) (hp : Measurable p) :
    (∫ ω, pathWeight G V t (p ω) ∂μ) ≤ Real.exp (M*t.val) := by
  have hle : ∀ᵐ ω ∂μ, pathWeight G V t (p ω) ≤ Real.exp (M*t.val) :=
    Eventually.of_forall fun ω => pathWeight_le_exp G V M hbound t (p ω)
      (timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable)
  simpa using integral_mono_ae (bridgeWeight_integrable μ G hG V hV M hbound t p hp)
    (integrable_const (Real.exp (M*t.val))) hle

end SFLean.Full.W.HFKA

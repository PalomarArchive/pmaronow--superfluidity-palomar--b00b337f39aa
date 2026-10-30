module

public import SFLean.W.HFKA.BridgeWeights
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.BHYP SFLean.Full.W.HFKA

/-- The scalar terms before their time-cube and operator identification. -/
def pathMomentTerm {X : Type} (G : Set X) (V : X → ℝ) (t : Defs.Paths.Duration)
    (n : ℕ) (p : Defs.Paths.Time → X) : ℝ :=
  if ∀ s, p s ∈ G then
    (-t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw)^n / (n.factorial : ℝ) else 0

theorem pathMomentTerm_zero {X : Type} (G : Set X) (V : X → ℝ)
    (t : Defs.Paths.Duration) (p : Defs.Paths.Time → X) :
    pathMomentTerm G V t 0 p = pathWeight G (fun _ => 0) t p := by
  simp [pathMomentTerm, pathWeight]

theorem pathMoment_hasSum {X : Type} (G : Set X) (V : X → ℝ)
    (t : Defs.Paths.Duration) (p : Defs.Paths.Time → X)
    (_hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    HasSum (fun n => pathMomentTerm G V t n p) (pathWeight G V t p) := by
  by_cases hs : ∀ s, p s ∈ G
  · simpa only [pathMomentTerm, pathWeight, ite_eq_left hs, ← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (-t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw)
  · simp only [pathMomentTerm, pathWeight, ite_eq_right hs]
    exact hasSum_zero

theorem pathMomentTerm_abs_le {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw)
    (n : ℕ) : |pathMomentTerm G V t n p| ≤ (M*t.val)^n / (n.factorial : ℝ) := by
  have ht := t.property
  have hI := timePotential_abs_le V M hbound p hi
  have hz : |-t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw| ≤ M*t.val := by
    rw [abs_mul, abs_neg, abs_of_pos t.property]
    nlinarith [t.property]
  unfold pathMomentTerm
  split
  · rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n.factorial)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz n) (by positivity)
  · simpa only [abs_zero] using (by positivity : (0 : ℝ) ≤ (M*t.val)^n / n.factorial)

theorem measurable_timePotential {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (V : X → ℝ) (hV : Measurable V) :
    Measurable (fun p : C(Defs.Paths.Time, X) => ∫ s, V (p s) ∂Fix2.OP.timeLaw) := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨timeLaw_mass⟩
  have h : Measurable (fun z : C(Defs.Paths.Time, X) × Defs.Paths.Time => V (z.1 z.2)) :=
    hV.comp (by fun_prop : Continuous
      (fun z : C(Defs.Paths.Time, X) × Defs.Paths.Time => z.1 z.2)).measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_pathMomentTerm {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (G : Set X) (hG : IsOpen G) (V : X → ℝ) (hV : Measurable V)
    (t : Defs.Paths.Duration) (n : ℕ) :
    Measurable (fun p : C(Defs.Paths.Time, X) => pathMomentTerm G V t n p) := by
  have hS : MeasurableSet {p : C(Defs.Paths.Time, X) | ∀ s, p s ∈ G} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset hG).measurableSet
  exact Measurable.ite hS
    (((measurable_const.mul (measurable_timePotential V hV)).pow_const n).div_const _)
    measurable_const

section Bridge

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Set X) (hG : IsOpen G) (V : X → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Ω → C(Defs.Paths.Time, X)) (hp : Measurable p)

include hG hV hM hbound hp

theorem bridgeMoment_integrable (n : ℕ) :
    Integrable (fun ω => pathMomentTerm G V t n (p ω)) μ := by
  apply (integrable_const ((M*t.val)^n / (n.factorial : ℝ))).mono'
    ((measurable_pathMomentTerm G hG V hV t n).comp hp).aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      pathMomentTerm_abs_le G V M hM hbound t (p ω)
      (timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable) n

/-- Integration commutes with the absolutely dominated scalar exponential series.
This theorem does not identify its terms with ordered operator products. -/
theorem bridgeMoment_hasSum :
    HasSum (fun n => ∫ ω, pathMomentTerm G V t n (p ω) ∂μ)
      (∫ ω, pathWeight G V t (p ω) ∂μ) := by
  apply hasSum_integral_of_dominated_convergence
    (fun n _ => (M*t.val)^n / (n.factorial : ℝ))
  · intro n
    exact ((measurable_pathMomentTerm G hG V hV t n).comp hp).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using pathMomentTerm_abs_le G V M hM hbound t (p ω)
        (timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable) n
  · exact Eventually.of_forall fun _ => Real.summable_pow_div_factorial _
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => pathMoment_hasSum G V t (p ω)
      (timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable)

theorem bridgeMoment_integral_abs_le (n : ℕ) :
    |∫ ω, pathMomentTerm G V t n (p ω) ∂μ| ≤ (M*t.val)^n / (n.factorial : ℝ) := by
  have hi := bridgeMoment_integrable μ G hG V hV M hM hbound t p hp n
  calc
    _ ≤ ∫ ω, ‖pathMomentTerm G V t n (p ω)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω => pathMomentTerm G V t n (p ω)) (μ := μ)
    _ ≤ ∫ _ω, (M*t.val)^n / (n.factorial : ℝ) ∂μ := by
      apply integral_mono_ae hi.norm (integrable_const _)
      exact Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs] using pathMomentTerm_abs_le G V M hM hbound t (p ω)
          (timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable) n
    _ = (M*t.val)^n / (n.factorial : ℝ) := by simp

end Bridge

/-- A uniform second-order error for small physical time. -/
theorem pathWeight_firstOrder_error {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (_hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw)
    (hsmall : M*t.val ≤ 1) :
    |pathWeight G V t p - pathWeight G (fun _ => 0) t p - pathMomentTerm G V t 1 p| ≤
      (M*t.val)^2 := by
  have hz : |-t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw| ≤ M*t.val := by
    rw [abs_mul, abs_neg, abs_of_pos t.property]
    nlinarith [timePotential_abs_le V M hbound p hi, t.property]
  by_cases hs : ∀ s, p s ∈ G
  · have hTaylor := Real.norm_exp_sub_one_sub_id_le
      (x := -t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw)
      (by simpa only [Real.norm_eq_abs] using hz.trans hsmall)
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hz 2
    simp only [Real.norm_eq_abs] at hTaylor
    simpa [pathWeight, pathMomentTerm, hs] using hTaylor.trans hpow
  · simp only [pathWeight, pathMomentTerm, ite_eq_right hs, sub_self, abs_zero]
    positivity

end SFLean.Full.W.HFKA05

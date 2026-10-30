module

public import SFLean.Full.Contrib.HFKA.Geometry
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.HFKA

open SFLean.Full.Contrib.BHYP

theorem timeLaw_mass : Fix2.OP.timeLaw univ = 1 := by
  have hc : Continuous Fix2.OP.clampTime := by unfold Fix2.OP.clampTime; fun_prop
  rw [Fix2.OP.timeLaw, Measure.map_apply hc.measurable MeasurableSet.univ]
  simp [Operators.realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]

theorem timePotential_integrable {X : Type} [MeasurableSpace X]
    (V : X → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (p : Defs.Paths.Time → X) (hp : Measurable p) :
    Integrable (fun s => V (p s)) Fix2.OP.timeLaw := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨timeLaw_mass⟩
  exact (integrable_const M).mono' (hV.comp hp).aestronglyMeasurable
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hbound (p s))

theorem timePotential_abs_le {X : Type} (V : X → ℝ) (M : ℝ)
    (hbound : ∀ x, |V x| ≤ M) (p : Defs.Paths.Time → X)
    (_hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    |∫ s, V (p s) ∂Fix2.OP.timeLaw| ≤ M := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨timeLaw_mass⟩
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := Fix2.OP.timeLaw) (f := fun s => V (p s)) (C := M)
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hbound (p s))

theorem pathWeight_nonneg {X : Type} (G : Set X) (V : X → ℝ)
    (t : Defs.Paths.Duration) (p : Defs.Paths.Time → X) : 0 ≤ pathWeight G V t p := by
  unfold pathWeight
  split <;> positivity

theorem pathWeight_le_exp {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    pathWeight G V t p ≤ Real.exp (M*t.val) := by
  have h := (abs_le.mp (timePotential_abs_le V M hbound p hi)).1
  unfold pathWeight
  split
  · apply Real.exp_le_exp.mpr
    nlinarith [t.property]
  · exact Real.exp_nonneg _

theorem pathWeight_survival_lower {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw)
    (hs : ∀ s, p s ∈ G) : Real.exp (-M*t.val) ≤ pathWeight G V t p := by
  have h := (abs_le.mp (timePotential_abs_le V M hbound p hi)).2
  rw [pathWeight, ite_eq_left hs]
  apply Real.exp_le_exp.mpr
  nlinarith [t.property]

theorem pathWeight_zero {X : Type} (G : Set X) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) :
    pathWeight G (fun _ => 0) t p = if ∀ s, p s ∈ G then 1 else 0 := by
  simp [pathWeight]

theorem pathWeight_add_const {X : Type} (G : Set X) (V : X → ℝ)
    (c : ℝ) (t : Defs.Paths.Duration) (p : Defs.Paths.Time → X)
    (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    pathWeight G (fun x => V x + c) t p = Real.exp (-t.val*c) * pathWeight G V t p := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨timeLaw_mass⟩
  by_cases hs : ∀ s, p s ∈ G
  · simp only [pathWeight, ite_eq_left hs, integral_add hi (integrable_const c),
      integral_const, probReal_univ, one_smul]
    rw [show -t.val * ((∫ s, V (p s) ∂Fix2.OP.timeLaw) + c) =
      -t.val*c + -t.val*(∫ s, V (p s) ∂Fix2.OP.timeLaw) by ring, Real.exp_add]
  · simp only [pathWeight, ite_eq_right hs, mul_zero]

theorem gaussianDensity_nonneg (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    0 ≤ gaussianDensity ι κ t x y := by
  unfold gaussianDensity
  apply Finset.prod_nonneg
  intro i _
  have hk := hκ i
  have ht := t.property
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

end SFLean.Full.W.HFKA

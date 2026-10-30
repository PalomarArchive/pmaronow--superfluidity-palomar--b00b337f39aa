module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! Finite sign laws for the N14b consistency model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace SFLean.Normal.ScalingModel

abbrev Cube := Fin 3 → Bool

def law : Measure Cube := (8 : ℝ≥0∞)⁻¹ • Measure.count

theorem law_probability : IsProbabilityMeasure law := by
  constructor
  norm_num [law, Measure.smul_apply, Fintype.card_pi, ENNReal.smul_def]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_law (f : Cube → ℝ) : ∫ ω, f ω ∂law = (∑ ω, f ω) / 8 := by
  rw [law, integral_smul_measure, integral_count]
  norm_num
  ring

def tripleEquiv : Bool × Bool × Bool ≃ Cube where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun ω := (ω 0, ω 1, ω 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv ω := by ext i; fin_cases i <;> rfl

theorem sum_cube (f : Cube → ℝ) :
    ∑ ω, f ω = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← tripleEquiv.sum_comp f]
  simp [Fintype.sum_prod_type, tripleEquiv]

def sign (b : Bool) : ℤ := if b then 1 else -1

def wind (m : ℕ) (ω : Cube) : Z3 := fun i => (m : ℤ) * sign (ω i)

def point (ω : Cube) : R3 := realWind (wind 1 ω)

theorem integral_sign (i : Fin 3) : ∫ ω, (sign (ω i) : ℝ) ∂law = 0 := by
  rw [integral_law, sum_cube]
  fin_cases i <;> norm_num [Fintype.sum_bool, sign]

theorem integral_sign_mul (i j : Fin 3) :
    ∫ ω, (sign (ω i) : ℝ) * (sign (ω j) : ℝ) ∂law = if i = j then 1 else 0 := by
  rw [integral_law, sum_cube]
  fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_bool, sign]

theorem variance_wind (m : ℕ) :
    variance (fun ω => (wind m ω 0 : ℝ)) law = (m : ℝ) ^ 2 := by
  letI := law_probability
  have hm : MemLp (fun ω => (wind m ω 0 : ℝ)) 2 law :=
    eLpNorm_lt_top_of_finite .of_discrete
  rw [variance_eq_sub hm]
  simp only [Pi.pow_apply]
  rw [integral_law, integral_law, sum_cube, sum_cube]
  norm_num [Fintype.sum_bool, wind, sign]
  ring

theorem mgf_wind (m : ℕ) (t : R3) :
    ∫ ω, Real.exp (dot t (wind m ω)) ∂law =
      ∏ i : Fin 3, Real.cosh ((m : ℝ) * t i) := by
  rw [integral_law]
  have h (ω : Cube) : Real.exp (dot t (wind m ω)) =
      ∏ i : Fin 3, Real.exp (t i * (m : ℝ) * (sign (ω i) : ℝ)) := by
    simp only [dot, wind, Int.cast_mul, Int.cast_natCast, ← Real.exp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) =>
    Real.exp (t i * (m : ℝ) * (sign b : ℝ)))]
  simp [Fintype.sum_bool, sign, Real.cosh_eq, Fin.prod_univ_succ]
  ring

def action (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Cube ≃ Cube where
  toFun ω i := if s i = 1 then ω (σ i) else !(ω (σ i))
  invFun ω i := if s (σ.symm i) = 1 then ω (σ.symm i) else !(ω (σ.symm i))
  left_inv ω := by
    ext i
    simp only [Equiv.symm_apply_apply]
    split <;> simp_all
  right_inv ω := by
    ext i
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    split <;> simp_all

theorem wind_action (m : ℕ) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (ω : Cube) :
    wind m (action σ s ω) = fun i => (s i : ℤ) * wind m ω (σ i) := by
  ext i
  rcases Int.units_eq_one_or (s i) with h | h <;>
    cases hb : ω (σ i) <;> simp [wind, action, sign, h, hb] <;> ring

theorem map_law_equiv (e : Cube ≃ Cube) : law.map e = law := by
  apply Measure.ext_of_singleton
  intro ω
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton ω)]
  have he : e ⁻¹' {ω} = {e.symm ω} := by ext x; simp [e.apply_eq_iff_eq_symm_apply]
  rw [he]
  simp [law, Measure.smul_apply, ENNReal.smul_def]

theorem symmetric_wind (m : ℕ) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) :
    law.map (fun ω i => (s i : ℤ) * wind m ω (σ i)) = law.map (wind m) := by
  rw [← funext (wind_action m σ s)]
  change law.map (wind m ∘ action σ s) = _
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), map_law_equiv]

def limitLaw : Measure R3 := law.map point

theorem limit_probability : IsProbabilityMeasure limitLaw := by
  letI := law_probability
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable point).aemeasurable).mpr law_probability

theorem integral_limit (f : R3 → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂limitLaw = ∫ ω, f (point ω) ∂law :=
  integral_map (measurable_of_countable point).aemeasurable hf.aestronglyMeasurable

theorem integrable_limit (f : R3 → ℝ) (hf : Measurable f) : Integrable f limitLaw := by
  letI := law_probability
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_of_countable point).aemeasurable).mpr Integrable.of_finite

theorem point_apply (ω : Cube) (i : Fin 3) : point ω i = (sign (ω i) : ℝ) := by
  simp [point, realWind, wind]

theorem limit_mean (i : Fin 3) : ∫ x, x i ∂limitLaw = 0 := by
  rw [integral_limit _ (by fun_prop)]
  simpa only [point_apply] using integral_sign i

theorem limit_second (i j : Fin 3) :
    ∫ x, x i * x j ∂limitLaw = if i = j then 1 else 0 := by
  rw [integral_limit _ (by fun_prop)]
  simpa only [point_apply] using integral_sign_mul i j

theorem limit_holds : WindingLimitHolds (1 / 8) 1 1 limitLaw (fun x => x) := by
  refine ⟨fun i => ⟨integrable_limit _ (by fun_prop), limit_mean i⟩,
    fun i j => integrable_limit _ (by fun_prop), ?_⟩
  intro u
  have h : 0 ≤ sqNorm u := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  unfold sqNorm at h
  simp only [pow_two] at h
  constructor <;> norm_num [limit_second, sqNorm, pow_two] <;> linarith

end SFLean.Normal.ScalingModel

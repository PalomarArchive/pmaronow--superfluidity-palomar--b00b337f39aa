module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P6, manuscript edaf382. -/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace SFLean.Normal.CoordinateLaw

theorem continuous_S : Continuous S := by
  unfold S; fun_prop

theorem sq_le_S (x : R3) (i : Fin 3) : x i ^ 2 ≤ S x :=
  Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

theorem S_nonneg (x : R3) : 0 ≤ S x := Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- clamp to `[-R, R]`. -/
def clamp (R y : ℝ) : ℝ := max (-R) (min y R)

theorem abs_clamp_le (R y : ℝ) (hR : 0 ≤ R) : |clamp R y| ≤ R := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem abs_clamp_le_abs (R y : ℝ) (hR : 0 ≤ R) : |clamp R y| ≤ |y| := by
  unfold clamp
  rcases le_total y R with h | h
  · rw [min_eq_left h]
    rcases le_total (-R) y with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg hR, abs_of_nonneg (by linarith)]
    exact h

/-- the truncation `g_R(x) = clamp(x_i) clamp(x_j)` as a bounded continuous function. -/
noncomputable def gR (R : ℝ) (hR : 0 ≤ R) (i j : Fin 3) : R3 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clamp R (x i) * clamp R (x j))
    (by unfold clamp; fun_prop) (R * R) (by
      intro x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_clamp_le R _ hR) (abs_clamp_le R _ hR) (abs_nonneg _) hR)

/-- pointwise truncation error: `|x_i x_j - g_R(x)| ≤ 2|x|⁴/R²` for `R > 0`. -/
theorem trunc_err (R : ℝ) (hR : 0 < R) (i j : Fin 3) (x : R3) :
    |x i * x j - clamp R (x i) * clamp R (x j)| ≤ 2 * (S x ^ 2 / R ^ 2) := by
  have hSi := sq_le_S x i
  have hSj := sq_le_S x j
  have hS0 := S_nonneg x
  by_cases h : |x i| ≤ R ∧ |x j| ≤ R
  · have hi : clamp R (x i) = x i := by
      unfold clamp; have h1 := abs_le.mp h.1
      rw [min_eq_left h1.2, max_eq_right h1.1]
    have hj : clamp R (x j) = x j := by
      unfold clamp; have h2 := abs_le.mp h.2
      rw [min_eq_left h2.2, max_eq_right h2.1]
    rw [hi, hj, sub_self, abs_zero]; positivity
  · have hbig : R ^ 2 ≤ S x := by
      rcases not_and_or.mp h with h' | h'
      · push Not at h'
        have : R ^ 2 < x i ^ 2 := by
          rw [← sq_abs (x i)]; exact pow_lt_pow_left₀ h' hR.le (by norm_num)
        linarith
      · push Not at h'
        have : R ^ 2 < x j ^ 2 := by
          rw [← sq_abs (x j)]; exact pow_lt_pow_left₀ h' hR.le (by norm_num)
        linarith
    have hci := abs_clamp_le_abs R (x i) hR.le
    have hcj := abs_clamp_le_abs R (x j) hR.le
    have h1 : |x i * x j - clamp R (x i) * clamp R (x j)| ≤ 2 * (|x i| * |x j|) := by
      calc _ ≤ |x i * x j| + |clamp R (x i) * clamp R (x j)| := abs_sub _ _
        _ = |x i| * |x j| + |clamp R (x i)| * |clamp R (x j)| := by rw [abs_mul, abs_mul]
        _ ≤ |x i| * |x j| + |x i| * |x j| := by gcongr
        _ = _ := by ring
    have h2 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    have hR2 : 0 < R ^ 2 := by positivity
    have h4 : S x ≤ S x ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ hR2]; nlinarith
    linarith

theorem integrable_S2 (μ : Measure R3) (M : ℝ)
    (hM : ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    Integrable (fun x => S x ^ 2) μ := by
  refine ⟨(continuous_S.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => by positivity))]
  exact lt_of_le_of_lt hM ENNReal.ofReal_lt_top

theorem integral_S2_le (μ : Measure R3) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    ∫ x, S x ^ 2 ∂μ ≤ M := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => S x ^ 2)
    (ae_of_all _ (fun x => by positivity)) (continuous_S.pow 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM0 hM

theorem integrable_prod (μ : Measure R3) [IsFiniteMeasure μ]
    (hS2 : Integrable (fun x => S x ^ 2) μ) (i j : Fin 3) :
    Integrable (fun x => x i * x j) μ := by
  refine Integrable.mono' (hS2.add (integrable_const 1))
    ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have := sq_le_S x i; have := sq_le_S x j; have := S_nonneg x
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), sq_nonneg (S x - 1),
    abs_nonneg (x i), abs_nonneg (x j)]

/-- The uniform `∫|x|⁴` bound passes to the weak limit. -/
theorem limit_S2_bound {ν : ℕ → ProbabilityMeasure R3} {ν' : ProbabilityMeasure R3}
    (hconv : Tendsto ν atTop (𝓝 ν')) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ k, ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂(ν k : Measure R3) ≤ ENNReal.ofReal M) :
    ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂(ν' : Measure R3) ≤ ENNReal.ofReal M := by
  have key : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (S x ^ 2) n) ∂(ν' : Measure R3) ≤
      ENNReal.ofReal M := by
    intro n
    let h : R3 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min (S x ^ 2) n) ((continuous_S.pow 2).min continuous_const) n (by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_right _ _)
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) h
    have hk : ∀ k, ∫ x, h x ∂(ν k : Measure R3) ≤ M := by
      intro k
      calc ∫ x, h x ∂(ν k : Measure R3) ≤ ∫ x, S x ^ 2 ∂(ν k : Measure R3) :=
            integral_mono (h.integrable _) (integrable_S2 _ M (hM k)) (fun x => min_le_left _ _)
        _ ≤ M := integral_S2_le _ M hM0 (hM k)
    have hlim : ∫ x, h x ∂(ν' : Measure R3) ≤ M := le_of_tendsto' ht hk
    have heq : ∫⁻ x, ENNReal.ofReal (min (S x ^ 2) n) ∂(ν' : Measure R3) =
        ENNReal.ofReal (∫ x, h x ∂(ν' : Measure R3)) :=
      (ofReal_integral_eq_lintegral_ofReal (h.integrable _)
        (ae_of_all _ (fun x => le_min (by positivity) (by positivity)))).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hlim
  have hsup : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (min (S x ^ 2) n) = ENNReal.ofReal (S x ^ 2) := by
    intro x
    apply le_antisymm
    · exact iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    · refine le_iSup_of_le ⌈S x ^ 2⌉₊ ?_
      rw [min_eq_left (Nat.le_ceil _)]
  have hmono : Monotone (fun (n : ℕ) (x : R3) => ENNReal.ofReal (min (S x ^ 2) n)) := by
    intro m n hmn x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hmn))
  calc ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂(ν' : Measure R3)
      = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (min (S x ^ 2) n) ∂(ν' : Measure R3) := by
        simp_rw [hsup]
    _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (S x ^ 2) n) ∂(ν' : Measure R3) :=
        lintegral_iSup (fun n => (((continuous_S.pow 2).min continuous_const).measurable).ennreal_ofReal)
          hmono
    _ ≤ ENNReal.ofReal M := iSup_le key

/-- `|∫ x_i x_j - ∫ g_R| ≤ 2M/R²` under a measure with `∫|x|⁴ ≤ M`. -/
theorem trunc_integral (μ : Measure R3) [IsProbabilityMeasure μ] (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂μ ≤ ENNReal.ofReal M) (R : ℝ) (hR : 0 < R)
    (i j : Fin 3) :
    |∫ x, x i * x j ∂μ - ∫ x, gR R hR.le i j x ∂μ| ≤ 2 * (M / R ^ 2) := by
  have hS2 := integrable_S2 μ M hM
  have hf := integrable_prod μ hS2 i j
  have hg := (gR R hR.le i j).integrable μ
  rw [← integral_sub hf hg]
  calc |∫ x, (x i * x j - gR R hR.le i j x) ∂μ|
      ≤ ∫ x, |x i * x j - gR R hR.le i j x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, 2 * (S x ^ 2 / R ^ 2) ∂μ := by
        apply integral_mono (hf.sub hg).abs ((hS2.div_const _).const_mul 2)
        intro x
        exact trunc_err R hR i j x
    _ = 2 * ((∫ x, S x ^ 2 ∂μ) / R ^ 2) := by rw [integral_const_mul, integral_div]
    _ ≤ 2 * (M / R ^ 2) := by
        gcongr
        exact integral_S2_le μ M hM0 hM

/-- Weak convergence plus `sup_k ∫|x|⁴ dν_k ≤ M` gives `∫ x_i x_j dν_k → ∫ x_i x_j dν'`. -/
theorem tendsto_second_moment {ν : ℕ → ProbabilityMeasure R3} {ν' : ProbabilityMeasure R3}
    (hconv : Tendsto ν atTop (𝓝 ν')) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ k, ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂(ν k : Measure R3) ≤ ENNReal.ofReal M)
    (i j : Fin 3) :
    Tendsto (fun k => ∫ x, x i * x j ∂(ν k : Measure R3)) atTop
      (𝓝 (∫ x, x i * x j ∂(ν' : Measure R3))) := by
  have hM' := limit_S2_bound hconv M hM0 hM
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := Real.sqrt (8 * (M + 1) / ε) with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 8 * (M + 1) / ε := Real.sq_sqrt (by positivity)
  have hsmall : 2 * (M / R ^ 2) ≤ ε / 4 := by
    rw [hR2]
    have : M / (8 * (M + 1) / ε) = M * ε / (8 * (M + 1)) := by field_simp
    rw [this]
    have h1 : M * ε / (8 * (M + 1)) ≤ ε / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) (gR R hR.le i j)
  rw [Metric.tendsto_atTop] at hg
  obtain ⟨K, hK⟩ := hg (ε / 2) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  have e1 := trunc_integral (ν k : Measure R3) M hM0 (hM k) R hR i j
  have e2 := trunc_integral (ν' : Measure R3) M hM0 hM' R hR i j
  have e3 := hK k hk
  rw [Real.dist_eq] at e3 ⊢
  calc |∫ x, x i * x j ∂(ν k : Measure R3) - ∫ x, x i * x j ∂(ν' : Measure R3)|
      ≤ |∫ x, x i * x j ∂(ν k : Measure R3) - ∫ x, gR R hR.le i j x ∂(ν k : Measure R3)| +
        |∫ x, gR R hR.le i j x ∂(ν k : Measure R3) - ∫ x, gR R hR.le i j x ∂(ν' : Measure R3)| +
        |∫ x, gR R hR.le i j x ∂(ν' : Measure R3) - ∫ x, x i * x j ∂(ν' : Measure R3)| := by
        have := abs_sub_le (∫ x, x i * x j ∂(ν k : Measure R3))
          (∫ x, gR R hR.le i j x ∂(ν k : Measure R3)) (∫ x, x i * x j ∂(ν' : Measure R3))
        have := abs_sub_le (∫ x, gR R hR.le i j x ∂(ν k : Measure R3))
          (∫ x, gR R hR.le i j x ∂(ν' : Measure R3)) (∫ x, x i * x j ∂(ν' : Measure R3))
        linarith
    _ < ε := by
        rw [abs_sub_comm (∫ x, gR R hR.le i j x ∂(ν' : Measure R3))]
        linarith

end SFLean.Normal.CoordinateLaw

namespace SFLean.Normal
/-- P6 discharges the coordinate-law second-moment UI node. -/
theorem node_n12 : NodeN12Statement := by
  intro ν ν' hconv M hM0 hM
  have hlim := CoordinateLaw.limit_S2_bound hconv M hM0 hM
  refine ⟨hlim, ?_⟩
  intro i j
  exact ⟨CoordinateLaw.integrable_prod _ (CoordinateLaw.integrable_S2 _ M hlim) i j,
    (fun k => CoordinateLaw.integrable_prod _ (CoordinateLaw.integrable_S2 _ M (hM k)) i j),
    CoordinateLaw.tendsto_second_moment hconv M hM0 hM i j⟩
end SFLean.Normal

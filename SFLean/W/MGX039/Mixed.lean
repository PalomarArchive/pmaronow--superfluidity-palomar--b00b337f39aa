module

public import SFLean.W.MGX039.Bounds

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX039

open SFLean.Full.Magnetic
open SFLean.Full.Defs

def coefficientBound (p : Problem) : ℝ :=
  1 + (p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4

theorem coefficientBound_pos (p : Problem) : 0 < coefficientBound p := by
  unfold coefficientBound
  positivity

theorem coefficient_mul_bound (p : Problem) (hp : Valid p) (u : Jet p)
    (X : State p) (hX : X ∉ p.domain → Operators.scalar u X = 0)
    (d : Paths.Direction p.N) :
    ‖(coefficient p X d : ℂ) * Operators.scalar u X‖ ≤
      coefficientBound p * ‖Operators.scalar u X‖ := by
  classical
  by_cases hx : X ∈ p.domain
  · have hd : coefficient p X d ^ 2 ≤
        (p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (coefficient p X i))
        (Finset.mem_univ d)).trans (coefficient_sq_sum_le p hp X hx)
    have hb := coefficientBound_pos p
    have ha : |coefficient p X d| ≤ coefficientBound p := by
      have h := sq_nonneg ((p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4)
      rw [← sq_abs] at hd
      dsimp [coefficientBound] at *
      nlinarith [abs_nonneg (coefficient p X d)]
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right ha (norm_nonneg (Operators.scalar u X))
  · simp [hX hx]

def absL2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) : Lp ℝ 2 μ :=
  (Lp.memLp f).norm.toLp (fun X => ‖f X‖)

theorem absL2_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) : absL2 μ f =ᵐ[μ] fun X => ‖f X‖ :=
  (Lp.memLp f).norm.coeFn_toLp

theorem absL2_norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) : ‖absL2 μ f‖ = ‖f‖ := by
  rw [absL2, Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
  exact Lp.aestronglyMeasurable f

def majorant (p : Problem) (u : Jet p) (d : Paths.Direction p.N) :
    Lp ℝ 2 (Operators.torusLaw p.N p.M) :=
  absL2 _ (Operators.gradient u d) + coefficientBound p • absL2 _ (Operators.scalar u)

theorem majorant_ae (p : Problem) (u : Jet p) (d : Paths.Direction p.N) :
    majorant p u d =ᵐ[Operators.torusLaw p.N p.M] fun X =>
      ‖Operators.gradient u d X‖ + coefficientBound p * ‖Operators.scalar u X‖ := by
  filter_upwards [Lp.coeFn_add (absL2 _ (Operators.gradient u d))
      (coefficientBound p • absL2 _ (Operators.scalar u)),
    Lp.coeFn_smul (coefficientBound p) (absL2 _ (Operators.scalar u)),
    absL2_ae _ (Operators.gradient u d), absL2_ae _ (Operators.scalar u)]
    with X ha hb hc hd
  change (absL2 _ (Operators.gradient u d) +
    coefficientBound p • absL2 _ (Operators.scalar u)) X = _
  rw [ha, Pi.add_apply, hb, Pi.smul_apply, hc, hd, smul_eq_mul]

theorem majorant_norm (p : Problem) (u : Jet p) (d : Paths.Direction p.N) :
    ‖majorant p u d‖ ≤ (1 + coefficientBound p) * ‖u‖ := by
  calc
    _ ≤ ‖absL2 _ (Operators.gradient u d)‖ +
        ‖coefficientBound p • absL2 _ (Operators.scalar u)‖ := norm_add_le _ _
    _ = ‖Operators.gradient u d‖ + coefficientBound p * ‖Operators.scalar u‖ := by
      rw [norm_smul, absL2_norm, absL2_norm, Real.norm_eq_abs,
        abs_of_pos (coefficientBound_pos p)]
    _ ≤ ‖u‖ + coefficientBound p * ‖u‖ :=
      add_le_add (PiLp.norm_apply_le u (some d))
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u none)
          (coefficientBound_pos p).le)
    _ = _ := by ring

theorem integral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℝ 2 μ) : (∫ X, f X * g X ∂μ) ≤ ‖f‖ * ‖g‖ := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
    using real_inner_le_norm f g

theorem majorant_integral_bound (p : Problem) (v u : Jet p)
    (d : Paths.Direction p.N) :
    (∫ X, majorant p v d X * majorant p u d X ∂Operators.torusLaw p.N p.M) ≤
      (1 + coefficientBound p) ^ 2 * ‖v‖ * ‖u‖ := by
  calc
    _ ≤ ‖majorant p v d‖ * ‖majorant p u d‖ := integral_mul_le _ _ _
    _ ≤ ((1 + coefficientBound p) * ‖v‖) * ((1 + coefficientBound p) * ‖u‖) :=
      mul_le_mul (majorant_norm p v d) (majorant_norm p u d)
        (norm_nonneg _) (by positivity [coefficientBound_pos p])
    _ = _ := by ring

theorem magneticPair_bound (p : Problem) (hp : Valid p) (v : Jet p)
    (hv : v ∈ formDomain p) (u : Jet p) (hu : u ∈ formDomain p) :
    ‖magneticPair p v u‖ ≤
      ((Fintype.card (Paths.Direction p.N) : ℝ) * (1 + coefficientBound p) ^ 2 +
        p.bound) * ‖v‖ * ‖u‖ := by
  classical
  let μ := Operators.torusLaw p.N p.M
  have hprod (d : Paths.Direction p.N) :
      Integrable (fun X => majorant p v d X * majorant p u d X) μ :=
    (Lp.memLp (majorant p v d)).integrable_mul (Lp.memLp (majorant p u d))
  have hscalar : Integrable (fun X => ‖Operators.scalar v X‖ * ‖Operators.scalar u X‖) μ :=
    (Lp.memLp (Operators.scalar v)).norm.integrable_mul (Lp.memLp (Operators.scalar u)).norm
  have hb := hp.2.2.2.2.1
  have hmain : ‖magneticPair p v u‖ ≤ ∫ X,
      (∑ d : Paths.Direction p.N, majorant p v d X * majorant p u d X) +
        p.bound * (‖Operators.scalar v X‖ * ‖Operators.scalar u X‖) ∂μ := by
    apply norm_integral_le_of_norm_le
      ((integrable_finsetSum _ (fun d _ => hprod d)).add (hscalar.const_mul p.bound))
    filter_upwards [scalar_supported p hp v hv, scalar_supported p hp u hu,
      ae_all_iff.mpr (majorant_ae p v), ae_all_iff.mpr (majorant_ae p u)]
      with X hvX huX hvM huM
    dsimp [magneticIntegrand]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => ?_))
      rw [norm_mul, starRingEnd_apply, norm_star, hvM d, huM d]
      apply mul_le_mul
      · exact (norm_sub_le _ _).trans (by
          simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using
            add_le_add (le_refl ‖Operators.gradient v d X‖)
              (coefficient_mul_bound p hp v X hvX d))
      · exact (norm_sub_le _ _).trans (by
          simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using
            add_le_add (le_refl ‖Operators.gradient u d X‖)
              (coefficient_mul_bound p hp u X huX d))
      · exact norm_nonneg _
      · positivity [coefficientBound_pos p]
    · simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ p.bound * ‖Operators.scalar v X‖ * ‖Operators.scalar u X‖ := by
          gcongr
          exact hp.2.2.2.2.2.1 X
        _ = _ := by ring
  rw [integral_add, integral_finsetSum, integral_const_mul] at hmain
  · refine hmain.trans ?_
    calc
      _ ≤ (∑ _d : Paths.Direction p.N,
          (1 + coefficientBound p) ^ 2 * ‖v‖ * ‖u‖) + p.bound * (‖Operators.scalar v‖ * ‖Operators.scalar u‖) :=
        add_le_add (Finset.sum_le_sum (fun d _ => majorant_integral_bound p v u d))
          (mul_le_mul_of_nonneg_left (integral_norm_mul_le _ _ _) hb)
      _ ≤ (∑ _d : Paths.Direction p.N,
          (1 + coefficientBound p) ^ 2 * ‖v‖ * ‖u‖) + p.bound * (‖v‖ * ‖u‖) := by
        gcongr
        · exact PiLp.norm_apply_le v none
        · exact PiLp.norm_apply_le u none
      _ = _ := by simp; ring
  · exact fun d _ => hprod d
  · exact integrable_finsetSum _ (fun d _ => hprod d)
  · exact hscalar.const_mul _

theorem N14CoercivityStatement_holds : SFLean.Full.Magnetic.N14CoercivityStatement := by
  intro hint p hp
  let B := (Fintype.card (Paths.Direction p.N) : ℝ) * (1 + coefficientBound p) ^ 2 + p.bound
  let C := B + |shift p + 1| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity [hp.2.2.2.2.1]
  refine ⟨C, by dsimp [C]; positivity, shiftedPair_lower hint p hp, ?_⟩
  intro v hv u hu
  have hs : ‖Operators.scalar v‖ * ‖Operators.scalar u‖ ≤ ‖v‖ * ‖u‖ :=
    mul_le_mul (PiLp.norm_apply_le v none) (PiLp.norm_apply_le u none)
      (norm_nonneg _) (norm_nonneg _)
  calc
    ‖shiftedPair p v u‖ ≤ ‖magneticPair p v u‖ +
        ‖((shift p + 1 : ℝ) : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar u)‖ :=
      norm_add_le _ _
    _ ≤ B * ‖v‖ * ‖u‖ + |shift p + 1| * (‖v‖ * ‖u‖) := by
      apply add_le_add (magneticPair_bound p hp v hv u hu)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans hs) (abs_nonneg _)
    _ ≤ C * ‖v‖ * ‖u‖ := by dsimp [C]; nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg u)]

end SFLean.Full.W.MGX039

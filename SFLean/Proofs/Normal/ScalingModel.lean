module

public import SFLean.Proofs.Normal.ScalingModel_Parameters
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

/-!
# N14b: a nonzero scaling limit

The signs are uniform on a finite cube. Along the chosen positive-density
sequence the normalized winding is exactly that same sign vector.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace SFLean.Normal.ScalingModel

def countSeq (k : ℕ) : ℕ := (k + 1) ^ 6

def lengthSeq (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

theorem length_pos (k : ℕ) : 0 < lengthSeq k := by unfold lengthSeq; positivity

theorem density_seq (k : ℕ) : rhoL (countSeq k) (lengthSeq k) = 1 := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold rhoL countSeq lengthSeq
  push_cast
  rw [← pow_mul]
  norm_num
  exact hk

theorem count_tendsto : Tendsto countSeq atTop atTop := by
  exact (tendsto_pow_atTop (show 6 ≠ 0 by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem length_tendsto : Tendsto lengthSeq atTop atTop := by
  have h : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp h

theorem amplitude_seq (k : ℕ) : amplitude (countSeq k) (lengthSeq k) 256 = 16 * (k + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hq : proxy (countSeq k) (lengthSeq k) 256 = (16 * ((k : ℝ) + 1)) ^ 2 := by
    unfold proxy countSeq lengthSeq
    push_cast
    field_simp
    <;> ring
  unfold amplitude
  rw [hq, Real.sqrt_sq (by positivity)]
  have he : 16 * ((k : ℝ) + 1) = ((16 * (k + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [he, Nat.floor_natCast]

theorem scaled_seq (k : ℕ) :
    scaledWind gas (countSeq k) (lengthSeq k) 1 256 1 = point := by
  have hk : (16 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
  have hs : Real.sqrt (256 * 1 * lengthSeq k) = 16 * ((k : ℝ) + 1) := by
    have he : 256 * 1 * lengthSeq k = (16 * ((k : ℝ) + 1)) ^ 2 := by
      unfold lengthSeq
      ring
    rw [he, Real.sqrt_sq (by positivity)]
  funext ω
  apply PiLp.ext
  intro i
  simp only [scaledWind, gas, amplitude_seq, hs, realWind, wind, point]
  simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_one, Nat.cast_one]
  change (16 * ((k : ℝ) + 1))⁻¹ * (((16 * (k + 1) : ℕ) : ℝ) * (sign (ω i) : ℝ)) =
    (1 : ℝ) * (sign (ω i) : ℝ)
  push_cast
  field_simp
  <;> ring

theorem regime : WindingScalingRegime 1 (1 / 16) 2 1 1 (1 / 256) := by
  have hd : 1 < dRho 2 1 1 := by
    simpa [dRho] using Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 3 / 2 by norm_num)
  have hlogpos : 0 < Real.log (dRho 2 1 1) := Real.log_pos hd
  have hlog : Real.log (dRho 2 1 1) < 16 := by
    simp only [dRho, one_pow, mul_one, Real.one_rpow]
    rw [Real.log_rpow (by norm_num)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, hd, by norm_num, ?_⟩
  unfold Tstar
  apply (lt_div_iff₀ hlogpos).mpr
  norm_num
  linarith

theorem std_seq (k : ℕ) : Std gas (countSeq k) (lengthSeq k) 1 (1 / 256)⁻¹ := by
  exact ⟨by have h : 0 < countSeq k := by unfold countSeq; positivity
            omega, length_pos k, by norm_num, by norm_num, trivial⟩

theorem distribution_seq :
    letI hprob : ∀ k : ℕ, IsProbabilityMeasure (gas.μ (countSeq k) (lengthSeq k) 1 256) :=
      fun _ => law_probability
    letI hlimit := limit_probability
    TendstoInDistribution (fun k => scaledWind gas (countSeq k) (lengthSeq k) 1 256 1)
      atTop (fun x : R3 => x) (fun k => gas.μ (countSeq k) (lengthSeq k) 1 256) limitLaw := by
  letI hprob : ∀ k : ℕ, IsProbabilityMeasure (gas.μ (countSeq k) (lengthSeq k) 1 256) :=
      fun _ => law_probability
  letI hlimit := limit_probability
  simp_rw [scaled_seq]
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (μ := fun k => gas.μ (countSeq k) (lengthSeq k) 1 256)
    (fun _ => (measurable_of_countable (α := Cube) point).aemeasurable)
    measurable_id.aemeasurable).mpr
  intro f
  change Tendsto (fun _ : ℕ => ∫ ω, f (point ω) ∂law) atTop (𝓝 (∫ x, f x ∂limitLaw))
  rw [← integral_limit (fun x => f x) f.measurable]
  exact tendsto_const_nhds

end ScalingModel

/-- N14b: the Chapter 3 and Theorem 1.1 imports have a model with identity limit covariance. -/
theorem node_n14b : NodeN14bStatement := by
  open ScalingModel in
  refine ⟨gas, 1, 1 / 8, 2, 1, 1, 1 / 256, countSeq, lengthSeq,
    basic, mgf, sym, pc, theorem11, regime, std_seq, count_tendsto, length_tendsto, ?_,
    limitLaw, limit_probability, ?_, limit_holds, ?_⟩
  · simpa only [density_seq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · refine ⟨fun _ => law_probability, ?_⟩
    convert distribution_seq using 1 <;> norm_num
  · have h := limit_second 0 0
    simpa only [ite_true, pow_two] using (show (0 : ℝ) < ∫ x, x 0 * x 0 ∂limitLaw by rw [h]; norm_num)

end SFLean.Normal

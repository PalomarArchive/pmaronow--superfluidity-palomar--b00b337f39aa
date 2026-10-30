module

public import SFLean.W.THX002.KernelPair
public import SFLean.Full.Thermal.Spatial.Tilt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID02

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

variable {g : Geometry} {j : ℕ}

def rootTerm (ρ : State g j) (k : ℕ) (Q : Config j × Config j) : ℂ :=
  (Real.sqrt (ρ.weight k) : ℂ) * (ρ.vector k).1 Q.1 * star ((ρ.vector k).1 Q.2)

theorem rootTerm_measurable (ρ : State g j) (k : ℕ) : Measurable (rootTerm ρ k) :=
  (measurable_const.mul ((Lp.stronglyMeasurable (ρ.vector k).1).measurable.comp
    measurable_fst)).mul (continuous_star.measurable.comp
      ((Lp.stronglyMeasurable (ρ.vector k).1).measurable.comp measurable_snd))

theorem rootTerm_memLp (ρ : State g j) (k : ℕ) :
    MemLp (rootTerm ρ k) 2 ((configLaw g j).prod (configLaw g j)) := by
  have := THX002.configLaw_sigmaFinite g j
  apply (memLp_two_iff_integrable_sq_norm (rootTerm_measurable ρ k).aestronglyMeasurable).mpr
  have h := ((THX002.scalar_norm_sq_integrable (ρ.vector k).1).mul_prod
    (THX002.scalar_norm_sq_integrable (ρ.vector k).1)).const_mul
      ((Real.sqrt (ρ.weight k)) ^ 2)
  convert h using 1
  funext Q
  simp only [rootTerm, norm_mul, norm_star, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_assoc]

def rootVector (ρ : State g j) (k : ℕ) :
    Lp ℂ 2 ((configLaw g j).prod (configLaw g j)) :=
  (rootTerm_memLp ρ k).toLp (rootTerm ρ k)

theorem rootVector_inner (ρ : State g j) (k l : ℕ) :
    inner ℂ (rootVector ρ k) (rootVector ρ l) =
      ((Real.sqrt (ρ.weight k) * Real.sqrt (ρ.weight l) : ℝ) : ℂ) *
        inner ℂ (ρ.vector k).1 (ρ.vector l).1 * inner ℂ (ρ.vector l).1 (ρ.vector k).1 := by
  have := THX002.configLaw_sigmaFinite g j
  rw [L2.inner_def]
  calc
    _ = ∫ Q : Config j × Config j,
        (((Real.sqrt (ρ.weight k) * Real.sqrt (ρ.weight l) : ℝ) : ℂ) *
          inner ℂ ((ρ.vector k).1 Q.1) ((ρ.vector l).1 Q.1)) *
          inner ℂ ((ρ.vector l).1 Q.2) ((ρ.vector k).1 Q.2)
          ∂(configLaw g j).prod (configLaw g j) := by
      apply integral_congr_ae
      filter_upwards [(rootTerm_memLp ρ k).coeFn_toLp,
        (rootTerm_memLp ρ l).coeFn_toLp] with Q hk hl
      change inner ℂ ((rootTerm_memLp ρ k).toLp _ Q)
        ((rootTerm_memLp ρ l).toLp _ Q) = _
      rw [hk, hl]
      simp only [rootTerm, RCLike.inner_apply, starRingEnd_apply, star_mul, star_star,
        Complex.ofReal_mul]
      simp only [show ∀ x : ℝ, star (x : ℂ) = (x : ℂ) from fun x => Complex.conj_ofReal x]
      ring
    _ = _ := by
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_prod_mul
        (fun X => inner ℂ ((ρ.vector k).1 X) ((ρ.vector l).1 X))
        (fun Y => inner ℂ ((ρ.vector l).1 Y) ((ρ.vector k).1 Y)),
        ← L2.inner_def, ← L2.inner_def]

theorem rootVector_orthogonal {ρ : State g j} (hρ : spectralStateValid ρ) (k l : ℕ) :
    inner ℂ (rootVector ρ k) (rootVector ρ l) =
      if k = l then (ρ.weight k : ℂ) else 0 := by
  rw [rootVector_inner]
  by_cases hk : 0 < ρ.weight k
  · by_cases hl : 0 < ρ.weight l
    · by_cases hkl : k = l
      · subst l
        rw [inner_self_eq_norm_sq_to_K, hρ.2.2.1 k hk]
        simpa using congrArg Complex.ofReal (Real.mul_self_sqrt (hρ.1 k))
      · rw [hρ.2.2.2 k l hk hl hkl, mul_zero, zero_mul, ite_eq_right hkl]
    · have hz : ρ.weight l = 0 := le_antisymm (le_of_not_gt hl) (hρ.1 l)
      have hkl : k ≠ l := by intro he; subst l; simp [hz] at hk
      simp [hz, hkl]
  · have hz : ρ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hρ.1 k)
    simp [hz]

theorem rootVector_sum_norm_sq {ρ : State g j} (hρ : spectralStateValid ρ) (s : Finset ℕ) :
    ‖∑ k ∈ s, rootVector ρ k‖ ^ 2 = ∑ k ∈ s, ρ.weight k := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, rootVector_orthogonal hρ]
  simp

theorem rootTerm_sum_coe (ρ : State g j) (s : Finset ℕ) :
    (∑ k ∈ s, rootVector ρ k) =ᵐ[(configLaw g j).prod (configLaw g j)]
      (fun Q => ∑ k ∈ s, rootTerm ρ k Q) := by
  filter_upwards [Lp.coeFn_finsetSum s (rootVector ρ),
    ae_all_iff.mpr (fun k => (rootTerm_memLp ρ k).coeFn_toLp)] with Q hQ hall
  rw [hQ]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => hall k)

theorem l2norm_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : (∫ X, ‖u X‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq]

theorem rootTerm_sum_lintegral {ρ : State g j} (hρ : spectralStateValid ρ) (s : Finset ℕ) :
    (∫⁻ Q, ENNReal.ofReal (‖∑ k ∈ s, rootTerm ρ k Q‖ ^ 2)
      ∂(configLaw g j).prod (configLaw g j)) ≤ 1 := by
  have hi : Integrable (fun Q => ‖(∑ k ∈ s, rootVector ρ k) Q‖ ^ 2)
      ((configLaw g j).prod (configLaw g j)) :=
    (Lp.memLp (∑ k ∈ s, rootVector ρ k)).integrable_norm_pow (by norm_num)
  calc
    _ = ∫⁻ Q, ENNReal.ofReal (‖(∑ k ∈ s, rootVector ρ k) Q‖ ^ 2)
        ∂(configLaw g j).prod (configLaw g j) :=
      lintegral_congr_ae ((rootTerm_sum_coe ρ s).fun_comp (fun z => ENNReal.ofReal (‖z‖ ^ 2))).symm
    _ = ENNReal.ofReal (∑ k ∈ s, ρ.weight k) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), l2norm_integral,
        rootVector_sum_norm_sq hρ]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (hρ.2.1.tsum_eq ▸ hρ.2.1.summable.sum_le_tsum s (fun k _ => hρ.1 k))

theorem halfKernel_memLp {ρ : State g j} (hρ : spectralStateValid ρ) :
    MemLp (fun Q : Config j × Config j => halfKernel ρ Q.1 Q.2) 2
      ((configLaw g j).prod (configLaw g j)) := by
  let F (n : ℕ) (Q : Config j × Config j) :=
    ENNReal.ofReal (‖∑ k ∈ Finset.range n, rootTerm ρ k Q‖ ^ 2)
  have hm (n : ℕ) : Measurable (F n) :=
    ((Finset.measurable_sum _ (fun k _ => rootTerm_measurable ρ k)).norm.pow_const 2).ennreal_ofReal
  have hle (Q : Config j × Config j) :
      ENNReal.ofReal (‖halfKernel ρ Q.1 Q.2‖ ^ 2) ≤ liminf (fun n => F n Q) atTop := by
    by_cases hs : Summable (fun k => rootTerm ρ k Q)
    · have ht := ((ENNReal.continuous_ofReal.tendsto _).comp
        ((hs.hasSum.tendsto_sum_nat).norm.pow 2)).liminf_eq
      exact le_of_eq ht.symm
    · have hz : halfKernel ρ Q.1 Q.2 = 0 := tsum_eq_zero_of_not_summable hs
      simp only [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
      exact bot_le
  have hb : (∫⁻ Q, ENNReal.ofReal (‖halfKernel ρ Q.1 Q.2‖ ^ 2)
      ∂(configLaw g j).prod (configLaw g j)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ Q, liminf (fun n => F n Q) atTop ∂(configLaw g j).prod (configLaw g j) :=
        lintegral_mono hle
      _ ≤ liminf (fun n => ∫⁻ Q, F n Q ∂(configLaw g j).prod (configLaw g j)) atTop :=
        lintegral_liminf_le hm
      _ ≤ 1 := liminf_le_of_frequently_le
        (Filter.Eventually.of_forall (fun n => rootTerm_sum_lintegral hρ (Finset.range n))).frequently
  apply (memLp_two_iff_integrable_sq_norm
    (Measurable.tsum (fun k => rootTerm_measurable ρ k)).aestronglyMeasurable).mpr
  refine ⟨((Measurable.tsum (fun k => rootTerm_measurable ρ k)).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [Real.enorm_of_nonneg (sq_nonneg _), halfKernel, rootTerm] using hb.trans_lt (by simp)

end SFLean.Full.W.RESID02

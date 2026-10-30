module

public import SFLean.W.CC01.CFK.BufferedExhaustion
public import SFLean.W.CC01.CFK.SupportedLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

theorem cutoff_scalar_tendsto {N : ℕ} {Ω : Set (Ambient N)}
    (χ : ℕ → Ambient N → ℝ)
    (hm : ∀ n, MemLp (fun X => (χ n X : ℂ)) ∞ (ambientLaw N))
    (hb : ∀ n X, 0 ≤ χ n X ∧ χ n X ≤ 1)
    (ht : ∀ X ∈ Ω, Tendsto (fun n => χ n X) atTop (𝓝 1))
    (g : ContainerL2 N) (hz : ∀ᵐ X ∂ambientLaw N, X ∉ Ω → g X = 0) :
    Tendsto (fun n => OAI.L2Multiplier.clm (fun X => (χ n X : ℂ)) (hm n) g)
      atTop (𝓝 g) := by
  let F (n : ℕ) := (fun X => (χ n X : ℂ)) * (g : Ambient N → ℂ)
  have hF (n : ℕ) : MemLp (F n) 2 (ambientLaw N) := (hm n).mul (Lp.memLp g)
  have hsq : Integrable (fun X => ‖g X‖ ^ 2) (ambientLaw N) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hlim : ∀ᵐ X ∂ambientLaw N, Tendsto (fun n => F n X) atTop (𝓝 (g X)) := by
    filter_upwards [hz] with X hz
    by_cases hX : X ∈ Ω
    · simpa only [F, Pi.mul_apply, Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht X hX)).mul
          (tendsto_const_nhds (x := g X)))
    · simp only [F, Pi.mul_apply, hz hX, mul_zero]
      exact tendsto_const_nhds
  have hnorm (n : ℕ) (X : Ambient N) : ‖F n X - g X‖ ^ 2 ≤ 4 * ‖g X‖ ^ 2 := by
    have hbχ : ‖(χ n X : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb n X).1]
      exact (hb n X).2
    have hf : ‖F n X‖ ≤ ‖g X‖ := by
      dsimp only [F, Pi.mul_apply]
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hbχ (norm_nonneg (g X))
    have H := (norm_sub_le (F n X) (g X)).trans (add_le_add hf (le_refl ‖g X‖))
    nlinarith [norm_nonneg (F n X - g X), norm_nonneg (g X)]
  have H : Tendsto (fun n => ∫ X, ‖F n X - g X‖ ^ 2 ∂ambientLaw N) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun X => 4 * ‖g X‖ ^ 2)
      (F := fun n X => ‖F n X - g X‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun n => ((hF n).aestronglyMeasurable.sub (Lp.memLp g).aestronglyMeasurable).norm.pow 2)
      (hsq.const_mul 4) (fun n => Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hnorm n X) ?_
    · simpa only [integral_zero] using H
    · filter_upwards [hlim] with X hX
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hX.sub (tendsto_const_nhds (x := g X))).norm.pow 2
  have he (n : ℕ) : OAI.L2Multiplier.clm (fun X => (χ n X : ℂ)) (hm n) g =
      (hF n).toLp (F n) := rfl
  have hd (n : ℕ) : dist ((hF n).toLp (F n)) g ^ 2 =
      ∫ X, ‖F n X - g X‖ ^ 2 ∂ambientLaw N := by
    have he : (hF n).toLp (F n) - g =
        ((hF n).sub (Lp.memLp g)).toLp (F n - (g : Ambient N → ℂ)) := by
      rw [MemLp.toLp_sub (hF n) (Lp.memLp g), Lp.toLp_coeFn]
    rw [dist_eq_norm, he]
    exact OAI.HardSphere.norm_sq_toLp_eq_integral _
  simp_rw [he]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, ← hd, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp H

theorem exists_buffered_scalar_approximants (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (g : ContainerL2 N)
    (hz : ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → g X = 0) :
    ∃ χ : ℕ → JetMultiplier N,
      (∀ n, HasCompactSupport (χ n).toFun ∧
        tsupport (χ n).toFun ⊆ containerAllowed N U a) ∧
      (∀ n X, ‖(χ n).toFun X‖ ≤ 1) ∧
      Tendsto (fun n => (χ n).onScalar g) atTop (𝓝 g) := by
  obtain ⟨f, hf⟩ := exists_buffer_cutoffs N U a hU
  let χ := fun n => cutoffMultiplier (f n) (hf n).1 (hf n).2.1 (hf n).2.2.2.1
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hf n).2.1.comp_left (g := Complex.ofReal) rfl,
      (tsupport_comp_subset (g := Complex.ofReal) (by simp) (f n)).trans (hf n).2.2.1⟩
  · intro n X
    change ‖(f n X : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hf n).2.2.2.2.1 X).1]
    exact ((hf n).2.2.2.2.1 X).2
  · exact cutoff_scalar_tendsto f (fun n => (χ n).bounded) (fun n => (hf n).2.2.2.2.1)
      (fun X hX => buffer_cutoffs_tendsto hU f (fun n => (hf n).2.2.2.2.2) hX) g hz

end SFLean.Full.W.CC01.CFK

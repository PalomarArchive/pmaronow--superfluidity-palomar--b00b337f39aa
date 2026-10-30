module

public import SFLean.W.HFKA01.JetMultiplier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01



theorem scalar_multiplier_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℕ → Euclidean ι → ℂ)
    (hm : ∀ n, MemLp (f n) ∞ (euclideanLaw ι))
    (hb : ∀ n X, ‖f n X‖ ≤ 1)
    (ht : ∀ X, Tendsto (fun n => f n X) atTop (𝓝 1)) (g : EuclideanL2 ι) :
    Tendsto (fun n => OAI.L2Multiplier.clm (f n) (hm n) g) atTop (𝓝 g) := by
  let F (n : ℕ) := f n * (g : Euclidean ι → ℂ)
  have hF (n : ℕ) : MemLp (F n) 2 (euclideanLaw ι) := (hm n).mul (Lp.memLp g)
  have hsq : Integrable (fun X => ‖g X‖ ^ 2) (euclideanLaw ι) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hlim (X : Euclidean ι) : Tendsto (fun n => F n X) atTop (𝓝 (g X)) := by
    simpa only [F, Pi.mul_apply, one_mul] using (ht X).mul (tendsto_const_nhds (x := g X))
  have hnorm (n : ℕ) (X : Euclidean ι) : ‖F n X - g X‖ ^ 2 ≤ 4 * ‖g X‖ ^ 2 := by
    have hf : ‖F n X‖ ≤ ‖g X‖ := by
      dsimp only [F, Pi.mul_apply]
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb n X) (norm_nonneg (g X))
    have H := (norm_sub_le (F n X) (g X)).trans (add_le_add hf (le_refl ‖g X‖))
    nlinarith [norm_nonneg (F n X - g X), norm_nonneg (g X)]
  have H : Tendsto (fun n => ∫ X, ‖F n X - g X‖ ^ 2 ∂euclideanLaw ι) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun X => 4 * ‖g X‖ ^ 2)
      (F := fun n X => ‖F n X - g X‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun n => ((hF n).aestronglyMeasurable.sub (Lp.memLp g).aestronglyMeasurable).norm.pow 2)
      (hsq.const_mul 4) (fun n => Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hnorm n X) (Eventually.of_forall fun X => by
          simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
            ((hlim X).sub (tendsto_const_nhds (x := g X))).norm.pow 2)
    simpa only [integral_zero] using H
  have hd (n : ℕ) : dist ((hF n).toLp (F n)) g ^ 2 =
      ∫ X, ‖F n X - g X‖ ^ 2 ∂euclideanLaw ι := by
    have he : (hF n).toLp (F n) - g =
        ((hF n).sub (Lp.memLp g)).toLp (F n - (g : Euclidean ι → ℂ)) := by
      rw [MemLp.toLp_sub (hF n) (Lp.memLp g), Lp.toLp_coeFn]
    rw [dist_eq_norm, he]
    exact OAI.HardSphere.norm_sq_toLp_eq_integral _
  change Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 g)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, ← hd, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp H

theorem jet_multiplier_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (χ : ℕ → JetMultiplier ι) (M : ℝ)
    (_hM : 0 ≤ M) (hb : ∀ n X, ‖(χ n).toFun X‖ ≤ 1)
    (ht : ∀ X, Tendsto (fun n => (χ n).toFun X) atTop (𝓝 1))
    (hd : ∀ n p X, ‖euclideanDerivative ι (χ n).toFun p X‖ ≤ M * bufferTime n)
    (u : Jet ι) : Tendsto (fun n => (χ n).onJet u) atTop (𝓝 u) := by
  have hs (g : EuclideanL2 ι) :
      Tendsto (fun n => (χ n).onScalar g) atTop (𝓝 g) :=
    scalar_multiplier_tendsto _ (fun n => (χ n).bounded) hb ht g
  have hg (p : ι) : Tendsto (fun n =>
      OAI.L2Multiplier.clm _ ((χ n).derivative_bounded p) (scalar u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn (n : ℕ) :
        ‖OAI.L2Multiplier.clm _ ((χ n).derivative_bounded p) (scalar u)‖ ≤
          (M * bufferTime n) * ‖scalar u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [OAI.L2Multiplier.coe_clm _ ((χ n).derivative_bounded p) (scalar u)]
        with X hX
      rw [hX, norm_mul]
      exact mul_le_mul_of_nonneg_right (hd n p X) (norm_nonneg _)
    apply squeeze_zero (fun n => norm_nonneg _) hn
    simpa only [mul_zero, zero_mul] using
      (bufferTime_tendsto.const_mul M).mul_const ‖scalar u‖
  have hp : Tendsto (fun n => ((χ n).onJet u).ofLp) atTop (𝓝 u.ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i with
    | none => exact hs (scalar u)
    | some p =>
      change Tendsto (fun n => gradient ((χ n).onJet u) p) atTop (𝓝 (gradient u p))
      simp_rw [multiplier_gradient]
      simpa only [add_zero] using (hs (gradient u p)).add (hg p)
  exact (PiLp.continuous_toLp 2 _).tendsto _ |>.comp hp


end SFLean.Full.W.HFKA01

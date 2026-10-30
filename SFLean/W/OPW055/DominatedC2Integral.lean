module

public import SFLean.Full.Operators.PathInterfaces
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace SFLean.Full.W.OPW055

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

/-- Continuity makes parameterwise bounds simultaneous outside one null set. -/
theorem ae_uniform_norm_le (F : ℝ → P → ℂ) (M : P → ℝ) (s : Set ℝ)
    (hc : ∀ p, Continuous (fun x => F x p))
    (hb : ∀ x ∈ s, ∀ᵐ p ∂μ, ‖F x p‖ ≤ M p) :
    ∀ᵐ p ∂μ, ∀ x ∈ s, ‖F x p‖ ≤ M p := by
  obtain ⟨t, htc, hts, hst⟩ := exists_countable_dense_subset s
  have ht : ∀ᵐ p ∂μ, ∀ x ∈ t, ‖F x p‖ ≤ M p :=
    (ae_ball_iff htc).2 (fun x hx => hb x (hts hx))
  filter_upwards [ht] with p hp
  intro x hx
  exact (closure_minimal hp (isClosed_le (hc p).norm continuous_const)) (hst hx)

/-- Local domination through order two gives regularity of the complex integral. -/
theorem contDiff_integral_of_local_domination (g : ℝ → P → ℂ)
    (hreg : ∀ p, ContDiff ℝ 2 (fun x => g x p))
    (hdom : ∀ r : ℝ, 0 < r → ∃ M : P → ℝ, Integrable M μ ∧
      ∀ j : ℕ, j ≤ 2 → ∀ x ∈ Icc (-r) r,
        AEStronglyMeasurable (fun p => iteratedDeriv j (fun s => g s p) x) μ ∧
        ∀ᵐ p ∂μ, ‖iteratedDeriv j (fun s => g s p) x‖ ≤ M p) :
    ContDiff ℝ 2 (fun x => ∫ p, g x p ∂μ) := by
  let D : ℕ → ℝ → P → ℂ := fun j x p => iteratedDeriv j (fun s => g s p) x
  have hc (j : ℕ) (hj : j ≤ 2) (p : P) : Continuous (fun x => D j x p) :=
    (hreg p).continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hlocal (x : ℝ) : ∃ s : Set ℝ, s ∈ 𝓝 x ∧ ∃ M : P → ℝ,
      Integrable M μ ∧ ∀ j : ℕ, j ≤ 2 → ∀ y ∈ s,
        AEStronglyMeasurable (D j y) μ ∧ ∀ᵐ p ∂μ, ‖D j y p‖ ≤ M p := by
    let r := |x| + 1
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨M, hM, hb⟩ := hdom r hr
    refine ⟨Icc (-r) r, Icc_mem_nhds ?_ ?_, M, hM, hb⟩
    · dsimp [r]
      linarith [neg_abs_le x]
    · dsimp [r]
      linarith [le_abs_self x]
  have hcontinuous (j : ℕ) (hj : j ≤ 2) :
      Continuous (fun x => ∫ p, D j x p ∂μ) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    obtain ⟨s, hs, M, hM, hb⟩ := hlocal x
    exact continuousAt_of_dominated
      (mem_of_superset hs (fun y hy => (hb j hj y hy).1))
      (mem_of_superset hs (fun y hy => (hb j hj y hy).2)) hM
      (Eventually.of_forall (fun p => (hc j hj p).continuousAt))
  have hd (j : ℕ) (hj : j < 2) (x : ℝ) :
      HasDerivAt (fun y => ∫ p, D j y p ∂μ) (∫ p, D (j + 1) x p ∂μ) x := by
    obtain ⟨s, hs, M, hM, hb⟩ := hlocal x
    have hj' : j ≤ 2 := le_of_lt hj
    have hj1 : j + 1 ≤ 2 := hj
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (mem_of_superset hs (fun y hy => (hb j hj' y hy).1))
      (hM.mono' (hb j hj' x (mem_of_mem_nhds hs)).1
        (hb j hj' x (mem_of_mem_nhds hs)).2)
      (hb (j + 1) hj1 x (mem_of_mem_nhds hs)).1
      (ae_uniform_norm_le (D (j + 1)) M s (hc (j + 1) hj1)
        (fun y hy => (hb (j + 1) hj1 y hy).2)) hM ?_).2
    exact Eventually.of_forall (fun p y _ => by
      change HasDerivAt (iteratedDeriv j (fun z => g z p))
        (iteratedDeriv (j + 1) (fun z => g z p) y) y
      rw [iteratedDeriv_succ]
      exact ((hreg p).differentiable_iteratedDeriv j (by exact_mod_cast hj) y).hasDerivAt)
  have h0 : deriv (fun x => ∫ p, D 0 x p ∂μ) = fun x => ∫ p, D 1 x p ∂μ :=
    funext (fun x => (hd 0 (by omega) x).deriv)
  have h1 : deriv (fun x => ∫ p, D 1 x p ∂μ) = fun x => ∫ p, D 2 x p ∂μ :=
    funext (fun x => (hd 1 (by omega) x).deriv)
  have hc1 : ContDiff ℝ 1 (fun x => ∫ p, D 1 x p ∂μ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hd 1 (by omega) x).differentiableAt, ?_⟩
    rw [h1]
    exact hcontinuous 2 le_rfl
  have hc2 : ContDiff ℝ 2 (fun x => ∫ p, D 0 x p ∂μ) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hd 0 (by omega) x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [h0]
      exact hc1
  simpa [D] using hc2

theorem DominatedC2IntegralStatement_holds :
    SFLean.Full.Operators.DominatedC2IntegralStatement (P := P) := by
  intro μ g hreg _hmeas hdom
  exact Complex.reCLM.contDiff.comp (contDiff_integral_of_local_domination g hreg hdom)

end SFLean.Full.W.OPW055

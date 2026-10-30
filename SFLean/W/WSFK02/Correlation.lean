module

public import SFLean.W.WSFK02.Energy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! The energy limit gives the scalar ODE for each basis-vector correlation. -/

noncomputable section
set_option autoImplicit false
open Set Filter ContinuousLinearMap
open scoped Topology

namespace SFLean.Full.W.WSFK02
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.WSFK

theorem right_derivative_of_increment {f : ℝ → ℝ} {a v : ℝ}
    (h : Tendsto (fun s : ℝ => s⁻¹ * (f (a+s) - f a)) (𝓝[>] 0) (𝓝 v)) :
    HasDerivWithinAt f v (Ici a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hs : Tendsto (fun s : ℝ => s-a) (𝓝[>] a) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun s : ℝ => s-a) a := by fun_prop
      have hh : Tendsto (fun s : ℝ => s-a) (𝓝 a) (𝓝 (a-a)) := hc.tendsto
      rw [sub_self] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show a < s from hs)
  change Tendsto (fun s : ℝ => (s-a)⁻¹ * (f s - f a)) (𝓝[>] a) (𝓝 v)
  simpa only [Function.comp_def, add_sub_cancel] using h.comp hs

theorem scalar_energy_ode (f : ℝ → ℝ) (E T : ℝ) (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (-E * f t) (Ici t) t) :
    f T = Real.exp (-E*T) * f 0 := by
  let q : ℝ → ℝ := fun t => Real.exp (E*t) * f t
  have hq : ContinuousOn q (Icc 0 T) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
  have hqd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q 0 (Ici t) t := by
    intro t ht
    have he := (((hasDerivAt_id t).const_mul E).exp).hasDerivWithinAt (s := Ici t)
    convert he.mul (hd t ht) using 1 <;> first | rfl | (dsimp [q]; ring)
  have heq := constant_of_has_deriv_right_zero hq hqd T ⟨hT, le_rfl⟩
  have heq' : Real.exp (E*T) * f T = f 0 := by simpa only [q, mul_zero, Real.exp_zero, one_mul] using heq
  apply mul_left_cancel₀ (Real.exp_ne_zero (E*T))
  rw [heq', ← mul_assoc, ← Real.exp_add]
  simp

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem basis_correlation_derivative (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (i : I) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => (inner ℂ (K.basis i) (P s (K.basis i))).re)
      (-K.energy i * (inner ℂ (K.basis i) (P t (K.basis i))).re) (Ici t) t := by
  have hg := energy_domain_preserved K P M hP t ht (K.basis i)
    (SDX036.basis_mem_formDomain K i)
  have hh := (basis_mixed_energy_limit K P M hP i (P t (K.basis i)) hg).neg
  apply right_derivative_of_increment
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hp : P (t+s) (K.basis i) = P s (P t (K.basis i)) := by
      rw [add_comm t s, hP.2.1 s t (le_of_lt hs) ht]
      rfl
    rw [hp]
    ring

theorem basis_correlation (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (i : I) (t : ℝ) (ht : 0 ≤ t) :
    (inner ℂ (K.basis i) (P t (K.basis i))).re = Real.exp (-t * K.energy i) := by
  have hc : ContinuousOn
      (fun s : ℝ => (inner ℂ (K.basis i) (P s (K.basis i))).re) (Icc 0 t) := by
    have hcl : Continuous
        (fun s : ℝ => (inner ℂ (K.basis i) (P (max 0 s) (K.basis i))).re) := by
      exact Complex.continuous_re.comp (continuous_const.inner (hP.2.2.1 (K.basis i)))
    apply hcl.continuousOn.congr
    intro s hs
    simp only [max_eq_right hs.1]
  have hh := scalar_energy_ode _ (K.energy i) t ht hc
    (fun s hs => basis_correlation_derivative K P M hP i s hs.1)
  simpa only [hP.1, one_apply_eq_self, inner_self_re, K.basis.orthonormal.norm_eq_one,
    one_pow, mul_one, mul_comm (K.energy i) t, neg_mul, mul_neg] using hh

end SFLean.Full.W.WSFK02

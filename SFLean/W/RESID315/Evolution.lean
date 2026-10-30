module

public import SFLean.W.RESID315.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.RESID315
open SFLean.Full.Operators

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]
  (D : Submodule ℂ (FormJet H ι)) (G : Submodule ℂ H) [CompleteSpace G]
  (P : ℝ → G →L[ℂ] G) (hP : EnergyFamily D G P)
  (u : FormJet H ι) (hu : u ∈ D) (x : G) (hx : scalar u = (x : H))
  (E : ℝ) (hweak : ∀ v ∈ D,
    kineticPair v u = (E : ℂ) * inner ℂ (scalar v) (scalar u))

include hP hu hx hweak

theorem weak_correlation_derivative (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => (inner ℂ x (P s x)).re)
      (-E * (inner ℂ x (P t x)).re) (Ici t) t := by
  have hy := energy_domain_preserved D G P hP t ht x ⟨u, hu, hx⟩
  have hh := (weak_mixed_limit D G P hP u hu x hx E hweak (P t x) hy).neg
  apply WSFK02.right_derivative_of_increment
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hp : P (t+s) x = P s (P t x) := by
      rw [add_comm t s, hP.2.1 s t hs.le ht]
      rfl
    rw [hp]
    ring

theorem weak_correlation (t : ℝ) (ht : 0 ≤ t) :
    (inner ℂ x (P t x)).re = Real.exp (-t * E) * ‖x‖^2 := by
  have hc : ContinuousOn (fun s : ℝ => (inner ℂ x (P s x)).re) (Icc 0 t) := by
    have hcl : Continuous (fun s : ℝ => (inner ℂ x (P (max 0 s) x)).re) :=
      Complex.continuous_re.comp (continuous_const.inner (hP.2.2.1 x))
    apply hcl.continuousOn.congr
    intro s hs
    simp only [max_eq_right hs.1]
  have hh := WSFK02.scalar_energy_ode _ E t ht hc
    (fun s hs => weak_correlation_derivative D G P hP u hu x hx E hweak s hs.1)
  simpa only [hP.1, one_apply_eq_self, WSFK02.inner_self_re,
    mul_comm E t, neg_mul, mul_neg] using hh

/-- The energy characterization determines evolution on any weak eigenvector. -/
theorem weak_semigroup_action (t : ℝ) (ht : 0 ≤ t) :
    P t x = (Real.exp (-t * E) : ℂ) • x := by
  let w : ℝ := Real.exp (-t * E)
  have hcorr := weak_correlation D G P hP u hu x hx E hweak t ht
  have hnorm : ‖P t x‖^2 = w^2 * ‖x‖^2 := by
    calc
      ‖P t x‖^2 = (inner ℂ x (P (t+t) x)).re := by
        rw [hP.2.1 t t ht ht]
        have hs : inner ℂ (P t x) (P t x) = inner ℂ x (P t (P t x)) :=
          (hP.2.2.2.1 t ht).isSymmetric x (P t x)
        exact (WSFK02.inner_self_re _).symm.trans (congrArg Complex.re hs)
      _ = Real.exp (-(t+t)*E) * ‖x‖^2 :=
        weak_correlation D G P hP u hu x hx E hweak (t+t) (add_nonneg ht ht)
      _ = _ := by
        rw [show -(t+t)*E = -t*E + -t*E by ring, Real.exp_add]
        simp only [w, pow_two]
  have hcross : (inner ℂ (P t x) ((w : ℂ) • x)).re = w^2 * ‖x‖^2 := by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, WSFK02.inner_re_swap, hcorr]
    dsimp only [w]
    ring
  have hw : ‖(w : ℂ) • x‖^2 = w^2 * ‖x‖^2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hz : ‖P t x - (w : ℂ) • x‖^2 = 0 := by
    have hn : ‖P t x - (w : ℂ) • x‖^2 = ‖P t x‖^2 -
        2 * (inner ℂ (P t x) ((w : ℂ) • x)).re + ‖(w : ℂ) • x‖^2 :=
      norm_sub_sq (𝕜 := ℂ) _ _
    rw [hnorm, hcross, hw] at hn
    nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (P t x - (w : ℂ) • x)]

end SFLean.Full.W.RESID315

module

public import SFLean.W.RESID303.Domain

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID303
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID303
open SFLean.Full.W.WSFK02

variable {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
  [CompleteSpace (energyCarrier D)] {W : Point → ℝ}
  {P : ℝ → energyCarrier D →L[ℂ] energyCarrier D} {M : ℝ}

theorem weak_correlation_derivative (hW : boundedField W)
    (hP : FormEnergyFamily D W P M) (u : Jet g j) (hu : u ∈ D) (e : ℝ)
    (hweak : ∀ z ∈ D, formPair W z u = (e : ℂ) * inner ℂ z.1 u.1)
    (f : energyCarrier D) (hf : u.1 = (f : Scalar g j)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => (inner ℂ f (P s f)).re)
      (-e * (inner ℂ f (P t f)).re) (Ici t) t := by
  have hz := form_domain_preserved D hP t ht f ⟨u, hu, hf⟩
  have hh := (weak_mixed_energy_limit D hW hP u hu e hweak f (P t f) hf hz).neg
  apply right_derivative_of_increment
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hp : P (t+s) f = P s (P t f) := by
      rw [add_comm t s, hP.2.1 s t (le_of_lt hs) ht]
      rfl
    rw [hp]
    ring

theorem weak_correlation (hW : boundedField W)
    (hP : FormEnergyFamily D W P M) (u : Jet g j) (hu : u ∈ D) (e : ℝ)
    (hweak : ∀ z ∈ D, formPair W z u = (e : ℂ) * inner ℂ z.1 u.1)
    (f : energyCarrier D) (hf : u.1 = (f : Scalar g j)) (hfn : ‖f‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (inner ℂ f (P t f)).re = Real.exp (-t * e) := by
  have hc : ContinuousOn (fun s : ℝ => (inner ℂ f (P s f)).re) (Icc 0 t) := by
    have hcl : Continuous (fun s : ℝ => (inner ℂ f (P (max 0 s) f)).re) :=
      Complex.continuous_re.comp (continuous_const.inner (hP.2.2.1 f))
    apply hcl.continuousOn.congr
    intro s hs
    simp only [max_eq_right hs.1]
  have hh := scalar_energy_ode _ e t ht hc
    (fun s hs => weak_correlation_derivative D hW hP u hu e hweak f hf s hs.1)
  have hself : (inner ℂ f f).re = 1 := by
    exact (inner_self_re (H := energyCarrier D) f).trans (by rw [hfn, one_pow])
  simpa only [hP.1, one_apply_eq_self, hself,
    mul_one, mul_comm e t, neg_mul, mul_neg] using hh

/-- The energy characterization acts on every normalized native weak
eigenvector; neither ordering nor completeness of a spectral family is needed. -/
theorem form_semigroup_weak_action (hW : boundedField W)
    (hP : FormEnergyFamily D W P M) (u : Jet g j) (hu : u ∈ D) (e : ℝ)
    (hweak : ∀ z ∈ D, formPair W z u = (e : ℂ) * inner ℂ z.1 u.1)
    (f : energyCarrier D) (hf : u.1 = (f : Scalar g j)) (hfn : ‖f‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    P t f = (Real.exp (-t * e) : ℂ) • f := by
  let w : ℝ := Real.exp (-t * e)
  have hcorr : (inner ℂ f (P t f)).re = w :=
    weak_correlation D hW hP u hu e hweak f hf hfn t ht
  have hnorm : ‖P t f‖^2 = w^2 := by
    calc
      ‖P t f‖^2 = (inner ℂ f (P (t+t) f)).re := by
        rw [hP.2.1 t t ht ht]
        change ‖P t f‖^2 = (inner ℂ f (P t (P t f))).re
        have hs : inner ℂ (P t f) (P t f) = inner ℂ f (P t (P t f)) :=
          isSelfAdjoint_iff_isSymmetric.mp (hP.2.2.2.1 t ht) f (P t f)
        exact (inner_self_re _).symm.trans (congrArg Complex.re hs)
      _ = Real.exp (-(t+t) * e) :=
        weak_correlation D hW hP u hu e hweak f hf hfn (t+t) (add_nonneg ht ht)
      _ = w^2 := by
        rw [show -(t+t) * e = -t * e + -t * e by ring, Real.exp_add]
        exact (pow_two w).symm
  have hcross : (inner ℂ (P t f) ((w : ℂ) • f)).re = w^2 := by
    have hi : inner ℂ (P t f) ((w : ℂ) • f) =
        (w : ℂ) * inner ℂ (P t f) f :=
      inner_smul_right (𝕜 := ℂ) (E := energyCarrier D) (P t f) f (w : ℂ)
    rw [hi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inner_re_swap (H := energyCarrier D) (P t f) f, hcorr]
    ring
  have hw : ‖(w : ℂ) • f‖^2 = w^2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hfn, mul_one, sq_abs]
  have hz : ‖P t f - (w : ℂ) • f‖^2 = 0 := by
    have hn := norm_sub_sq (𝕜 := ℂ) (P t f) ((w : ℂ) • f)
    change ‖P t f - (w : ℂ) • f‖^2 = ‖P t f‖^2 -
      2 * (inner ℂ (P t f) ((w : ℂ) • f)).re + ‖(w : ℂ) • f‖^2 at hn
    rw [hnorm, hcross, hw] at hn
    nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (P t f - (w : ℂ) • f)]

end SFLean.Full.W.RESID303

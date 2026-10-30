module

public import SFLean.Full.Contrib.RESID415S.Modulus
public import SFLean.W.RESID415S.Resolvent
public import SFLean.W.THX005.FormEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID415S

lemma modulus_norm {g : Geometry} {j : ℕ} {u m : Scalar g j}
    (he : ∀ᵐ X ∂configLaw g j, m X = (‖u X‖ : ℂ)) : ‖m‖ = ‖u‖ := by
  have hn : ∀ᵐ X ∂configLaw g j, ‖m X‖ = ‖u X‖ := by
    filter_upwards [he] with X hX
    rw [hX, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))

lemma modulus_inner_le {g : Geometry} {j : ℕ} {u m f : Scalar g j}
    (he : ∀ᵐ X ∂configLaw g j, m X = (‖u X‖ : ℂ))
    (hf : ∀ᵐ X ∂configLaw g j, Nonnegative (f X)) :
    (inner ℂ u f).re ≤ (inner ℂ m f).re := by
  change RCLike.re (inner ℂ u f) ≤ RCLike.re (inner ℂ m f)
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner u f),
    ← integral_re (L2.integrable_inner m f)]
  apply integral_mono_ae (L2.integrable_inner u f).re (L2.integrable_inner m f).re
  filter_upwards [he, hf] with X hX hfX
  change (f X * star (u X)).re ≤ (f X * star (m X)).re
  rw [hX]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hfX.1, zero_mul, sub_zero, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm (u X)) hfX.2

lemma modulus_fieldEnergy_le {g : Geometry} {j : ℕ} (W : Point → ℝ)
    {u m : Jet g j} (he : ∀ᵐ X ∂configLaw g j, m.1 X = (‖u.1 X‖ : ℂ))
    (hk : kinetic m ≤ kinetic u) : fieldEnergy W m ≤ fieldEnergy W u := by
  have hp : potential W m = potential W u := by
    apply integral_congr_ae
    filter_upwards [he] with X hX
    simp [hX]
  simp only [fieldEnergy, hp]
  exact sub_le_sub_right hk _

/-- The modulus contraction gives the weak maximum principle by the
variational comparison with the modulus of the weak solution. -/
theorem NativeWeakMaximumStatement_of_modulus (hmod : NativeModulusStatement) :
    NativeWeakMaximumStatement := by
  intro g hg r j W hr hj hW M _hM hWM c hc f u hf hu heq
  obtain ⟨m, hm, hmodulus, hk⟩ := hmod g hg r j hr hj u hu
  have hnorm := modulus_norm hmodulus
  have henergy := modulus_fieldEnergy_le W hmodulus hk
  have hpair := modulus_inner_le hmodulus hf
  let D := RESID220.labelledForm g r j
  let A : Jet g j → Jet g j → ℂ :=
    fun z w => formPair W z w + (c : ℂ) * inner ℂ z.1 w.1
  have hself (z : Jet g j) : A z z =
      ((fieldEnergy W z + c * ‖z.1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [A]
    rw [THW005.formPair_self, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have huA := heq u hu
  have hmA := heq m hm
  change A u u = inner ℂ u.1 f at huA
  change A m u = inner ℂ m.1 f at hmA
  have hsym : A u m = star (A m u) := by
    dsimp only [A]
    rw [star_add, star_mul, THX001.formPair_star W u m]
    simp only [Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
    ring
  have hquad : A (m - u) (m - u) = A m m + A u u - A m u - A u m := by
    dsimp only [A]
    rw [THX005.formPair_sub_right hW, THX005.formPair_sub_left hW,
      THX005.formPair_sub_left hW]
    simp only [Prod.fst_sub, inner_sub_left, inner_sub_right]
    ring
  have hdiff : (m - u) ∈ formDomain g r j univ false := D.sub_mem hm hu
  have hupper : (A (m - u) (m - u)).re ≤ 0 := by
    rw [hquad, hsym, hmA, huA, hself]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.star_def, Complex.conj_re]
    have hure := congrArg Complex.re huA
    rw [hself] at hure
    simp only [Complex.ofReal_re] at hure
    rw [hnorm]
    linarith
  have hlower : ‖(m - u).1‖ ^ 2 ≤ (A (m - u) (m - u)).re := by
    rw [hself, Complex.ofReal_re]
    have hn := THX001.shifted_energy_nonneg hW hWM (m - u)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ‖(m - u).1‖)]
  have hzero : (m - u).1 = 0 := by
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (m - u).1])
  have he : m.1 = u.1 := sub_eq_zero.mp hzero
  rw [← he]
  filter_upwards [hmodulus] with X hX
  rw [hX]
  exact nonnegative_ofReal (norm_nonneg _)

end SFLean.Full.W.RESID415S

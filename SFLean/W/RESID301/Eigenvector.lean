module

public import SFLean.W.RESID301.Domain
public import SFLean.Full.Operators.Foundation

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter ContinuousLinearMap
open scoped Topology

namespace SFLean.Full.W.RESID301
open Operators Contrib.RESID301

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]
  {D : Set (FormJet H ι)} {q : FormJet H ι → ℝ}
  {b : FormJet H ι → FormJet H ι → ℂ}
  {P : ℝ → physicalSpace D →L[ℂ] physicalSpace D} {M : ℝ}

omit [CompleteSpace H] [Fintype ι] in
theorem form_pair_add_left (hb : FormPairLaws D b q)
    {u v w : FormJet H ι} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D)
    (huv : u + v ∈ D) : b (u+v) w = b u w + b v w := by
  rw [hb.2.1 _ huv _ hw, hb.2.2.1 _ hw _ hu _ hv, star_add,
    ← hb.2.1 _ hu _ hw, ← hb.2.1 _ hv _ hw]

omit [CompleteSpace H] [Fintype ι] in
theorem form_energy_add (hb : FormPairLaws D b q)
    {u v : FormJet H ι} (hu : u ∈ D) (hv : v ∈ D) (huv : u+v ∈ D) :
    q (u+v) - q u - q v = 2 * (b u v).re := by
  have h : (q (u+v) : ℂ) =
      (q u : ℂ) + b u v + star (b u v) + (q v : ℂ) := by
    rw [← hb.1 _ huv, form_pair_add_left hb hu hv huv huv,
      hb.2.2.1 _ hu _ hu _ hv, hb.2.2.1 _ hv _ hu _ hv,
      hb.1 _ hu, hb.1 _ hv, hb.2.1 _ hv _ hu]
    ring
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at hr
  linarith

theorem family_mixed_energy_limit
    (hlin : ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D)
    (hb : FormPairLaws D b q) (hP : FormEnergyFamily D q P M)
    (u : FormJet H ι) (hu : u ∈ D) (e : ℝ)
    (he : ∀ v ∈ D, b v u = (e : ℂ) * inner ℂ (scalar v) (scalar u))
    (f : physicalSpace D) (hs : scalar u = (f : H))
    (v : FormJet H ι) (hv : v ∈ D)
    (g : physicalSpace D) (hs' : scalar v = (g : H)) :
    Tendsto (fun s : ℝ => s⁻¹ *
      ((inner ℂ f g).re - (inner ℂ f (P s g)).re))
      (𝓝[>] 0) (𝓝 (e * (inner ℂ f g).re)) := by
  obtain ⟨Q, hQ⟩ := hlin
  have huQ : u ∈ Q := by change u ∈ (Q : Set _); rw [hQ]; exact hu
  have hvQ : v ∈ Q := by change v ∈ (Q : Set _); rw [hQ]; exact hv
  have huv : u+v ∈ D := hQ ▸ Q.add_mem huQ hvQ
  have hsum : scalar (u+v) = ((f+g : physicalSpace D) : H) := by
    change scalar u + scalar v = (f : H) + (g : H)
    rw [hs, hs']
  have hq : q (u+v) - q u - q v = 2 * e * (inner ℂ f g).re := by
    rw [form_energy_add hb hu hv huv, hb.2.1 _ hu _ hv, he v hv, hs, hs']
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← inner_conj_symm]
    simp only [starRingEnd_self_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change 2 * (e * (inner ℂ f g).re) = 2 * e * (inner ℂ f g).re
    ring
  have hh := (((hP.2.2.2.2.2.2 _ huv (f+g) hsum).sub
    (hP.2.2.2.2.2.2 _ hu f hs)).sub (hP.2.2.2.2.2.2 _ hv g hs')).div_const 2
  rw [hq] at hh
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs0
    have h := WSFK02.energyDefect_add (P s) (hP.2.2.2.1 s hs0.le) f g
    dsimp only [WSFK02.energyDefect] at h
    linear_combination (s⁻¹ / 2) * h

theorem family_eigen_correlation_derivative
    (hlin : ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D)
    (hb : FormPairLaws D b q) (hP : FormEnergyFamily D q P M)
    (u : FormJet H ι) (hu : u ∈ D) (e : ℝ)
    (he : ∀ v ∈ D, b v u = (e : ℂ) * inner ℂ (scalar v) (scalar u))
    (f : physicalSpace D) (hs : scalar u = (f : H))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => (inner ℂ f (P s f)).re)
      (-e * (inner ℂ f (P t f)).re) (Ici t) t := by
  obtain ⟨v, hv, hs'⟩ := family_domain_preserved hP t ht f ⟨u, hu, hs⟩
  have hh := (family_mixed_energy_limit hlin hb hP u hu e he f hs v hv (P t f) hs').neg
  apply WSFK02.right_derivative_of_increment
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs0
    have hp : P (t+s) f = P s (P t f) := by
      rw [add_comm t s, hP.2.1 s t hs0.le ht]
      rfl
    rw [hp]
    ring

theorem family_eigen_correlation
    (hlin : ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D)
    (hb : FormPairLaws D b q) (hP : FormEnergyFamily D q P M)
    (u : FormJet H ι) (hu : u ∈ D) (e : ℝ)
    (he : ∀ v ∈ D, b v u = (e : ℂ) * inner ℂ (scalar v) (scalar u))
    (f : physicalSpace D) (hs : scalar u = (f : H))
    (t : ℝ) (ht : 0 ≤ t) :
    (inner ℂ f (P t f)).re = Real.exp (-t*e) * ‖f‖^2 := by
  have hc : ContinuousOn (fun s : ℝ => (inner ℂ f (P s f)).re) (Icc 0 t) := by
    have hcl : Continuous (fun s : ℝ => (inner ℂ f (P (max 0 s) f)).re) :=
      Complex.continuous_re.comp (continuous_const.inner (hP.2.2.1 f))
    apply hcl.continuousOn.congr
    intro s hs0
    simp only [max_eq_right hs0.1]
  have hh := WSFK02.scalar_energy_ode _ e t ht hc (fun s hs0 =>
    family_eigen_correlation_derivative hlin hb hP u hu e he f hs s hs0.1)
  simpa only [hP.1, one_apply_eq_self, WSFK02.inner_self_re, mul_comm e t,
    neg_mul, mul_neg] using hh

/-- Energy characterization and a full-domain weak equation determine the heat
action on one vector. No discrete spectrum is required. -/
theorem family_weakEigenvector_action
    (hlin : ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D)
    (hb : FormPairLaws D b q) (hP : FormEnergyFamily D q P M)
    (u : FormJet H ι) (hu : u ∈ D) (e : ℝ)
    (he : ∀ v ∈ D, b v u = (e : ℂ) * inner ℂ (scalar v) (scalar u))
    (f : physicalSpace D) (hs : scalar u = (f : H))
    (t : ℝ) (ht : 0 ≤ t) : P t f = (Real.exp (-t*e) : ℂ) • f := by
  let w := Real.exp (-t*e)
  have hc : (inner ℂ f (P t f)).re = w * ‖f‖^2 :=
    family_eigen_correlation hlin hb hP u hu e he f hs t ht
  have hn : ‖P t f‖^2 = w^2 * ‖f‖^2 := by
    calc
      ‖P t f‖^2 = (inner ℂ f (P (t+t) f)).re := by
        rw [hP.2.1 t t ht ht]
        exact (WSFK02.inner_self_re _).symm.trans (congrArg Complex.re
          ((hP.2.2.2.1 t ht).isSymmetric f (P t f)))
      _ = Real.exp (-(t+t)*e) * ‖f‖^2 :=
        family_eigen_correlation hlin hb hP u hu e he f hs (t+t) (add_nonneg ht ht)
      _ = w^2 * ‖f‖^2 := by
        rw [show -(t+t)*e = -t*e + -t*e by ring, Real.exp_add]
        exact congrArg (fun z => z * ‖f‖^2) (pow_two w).symm
  have hx : (inner ℂ (P t f) ((w : ℂ) • f)).re = w^2 * ‖f‖^2 := by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, WSFK02.inner_re_swap, hc]
    ring
  have hw : ‖(w : ℂ) • f‖^2 = w^2 * ‖f‖^2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hz : ‖P t f - (w : ℂ) • f‖^2 = 0 := by
    have hnorm : ‖P t f - (w : ℂ) • f‖^2 =
        ‖P t f‖^2 - 2 * (inner ℂ (P t f) ((w : ℂ) • f)).re +
          ‖(w : ℂ) • f‖^2 := norm_sub_sq (𝕜 := ℂ) _ _
    rw [hn, hx, hw] at hnorm
    linarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (P t f - (w : ℂ) • f)]

end SFLean.Full.W.RESID301

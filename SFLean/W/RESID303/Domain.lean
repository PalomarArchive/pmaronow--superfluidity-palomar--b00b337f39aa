module

public import SFLean.Full.Contrib.RESID303.Energy
public import SFLean.W.WSFK02.Correlation
public import SFLean.W.DEDUP12.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID303
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID303
open SFLean.Full.W.WSFK02

variable {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
  {W : Point → ℝ} {P : ℝ → energyCarrier D →L[ℂ] energyCarrier D} {M : ℝ}

theorem scalar_mem_energyCarrier (u : Jet g j) (hu : u ∈ D) :
    u.1 ∈ energyCarrier D :=
  Submodule.le_topologicalClosure _ ⟨u, hu, rfl⟩

theorem form_semigroup_commute (hP : FormEnergyFamily D W P M)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : Commute (P t) (P s) := by
  change (P t).comp (P s) = (P s).comp (P t)
  rw [← hP.2.1 t s ht hs, ← hP.2.1 s t hs ht, add_comm t s]

theorem form_shiftedDefect_positive [CompleteSpace (energyCarrier D)]
    (hP : FormEnergyFamily D W P M) (s : ℝ) (hs : 0 ≤ s) :
    (shiftedDefect P M s).IsPositive := by
  apply one_sub_positive
  · exact (show IsSelfAdjoint (Real.exp (-M*s) : ℂ) from Complex.conj_ofReal _).smul
      (hP.2.2.2.1 s hs)
  · intro x
    calc
      ‖(Real.exp (-M*s) : ℂ) • P s x‖ = Real.exp (-M*s) * ‖P s x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-M*s) * (Real.exp (M*s) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hP.2.2.2.2.1 s hs x) (Real.exp_nonneg _)
      _ = ‖x‖ := by rw [← mul_assoc, ← Real.exp_add]; simp

theorem form_domain_preserved [CompleteSpace (energyCarrier D)]
    (hP : FormEnergyFamily D W P M) (t : ℝ) (ht : 0 ≤ t)
    (f : energyCarrier D) (hf : ∃ u ∈ D, u.1 = (f : Scalar g j)) :
    ∃ u ∈ D, u.1 = (P t f : Scalar g j) := by
  obtain ⟨C, hC, hCf⟩ := (hP.2.2.2.2.2.1 f).mpr hf
  apply (hP.2.2.2.2.2.1 (P t f)).mp
  refine ⟨Real.exp (M*t)^2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro s hs hs1
  have hcomm : Commute (P t) (shiftedDefect P M s) := by
    change (P t).comp (shiftedDefect P M s) = (shiftedDefect P M s).comp (P t)
    apply ContinuousLinearMap.ext
    intro x
    simp only [shiftedDefect, comp_apply, sub_apply, one_apply_eq_self, smul_apply,
      map_sub, map_smul]
    have hc := congrArg (fun A : energyCarrier D →L[ℂ] energyCarrier D => A x)
      (form_semigroup_commute D hP s t hs.le ht).eq
    exact congrArg (fun z => P t x - (Real.exp (-M*s) : ℂ) • z) hc
  have h := positive_quadratic_bound (P t) (shiftedDefect P M s)
    (Real.exp (M*t)) (hP.2.2.2.1 t ht)
    (form_shiftedDefect_positive D hP s hs.le) hcomm
    (hP.2.2.2.2.1 t ht) f
  rw [shiftedDefect_pair, shiftedDefect_pair] at h
  apply h.trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hCf s hs hs1) (sq_nonneg (Real.exp (M*t)))

theorem fieldEnergy_add_cross (hW : boundedField W) (u v : Jet g j) :
    fieldEnergy W (u+v) - fieldEnergy W u - fieldEnergy W v =
      2 * (formPair W u v).re := by
  have hadd (z : Jet g j) : formPair W (u+v) z = formPair W u z + formPair W v z := by
    rw [SFLean.Full.W.THX001.formPair_star W (u+v) z,
      SFLean.Full.W.THW005.formPair_add_right hW, star_add,
      ← SFLean.Full.W.THX001.formPair_star W u z,
      ← SFLean.Full.W.THX001.formPair_star W v z]
  have h : formPair W (u+v) (u+v) =
      formPair W u u + formPair W u v +
        (formPair W v u + formPair W v v) := by
    rw [hadd,
      SFLean.Full.W.THW005.formPair_add_right hW,
      SFLean.Full.W.THW005.formPair_add_right hW]
  rw [SFLean.Full.W.THW005.formPair_self,
    SFLean.Full.W.THW005.formPair_self,
    SFLean.Full.W.THW005.formPair_self,
    SFLean.Full.W.THX001.formPair_star W v u] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hr
  linarith

theorem weak_energy_add (hW : boundedField W) (u v : Jet g j)
    (hv : v ∈ D) (e : ℝ)
    (hweak : ∀ z ∈ D, formPair W z u = (e : ℂ) * inner ℂ z.1 u.1) :
    fieldEnergy W (u+v) - fieldEnergy W u - fieldEnergy W v =
      2 * e * (inner ℂ u.1 v.1).re := by
  rw [fieldEnergy_add_cross hW, SFLean.Full.W.THX001.formPair_star W u v,
    hweak v hv]
  simp only [Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inner_re_swap v.1 u.1]
  ring

theorem weak_mixed_energy_limit [CompleteSpace (energyCarrier D)] (hW : boundedField W)
    (hP : FormEnergyFamily D W P M) (u : Jet g j) (hu : u ∈ D) (e : ℝ)
    (hweak : ∀ z ∈ D, formPair W z u = (e : ℂ) * inner ℂ z.1 u.1)
    (f z : energyCarrier D) (hf : u.1 = (f : Scalar g j))
    (hz : ∃ v ∈ D, v.1 = (z : Scalar g j)) :
    Tendsto (fun s : ℝ => s⁻¹ * ((inner ℂ f z).re - (inner ℂ f (P s z)).re))
      (𝓝[>] 0) (𝓝 (e * (inner ℂ f z).re)) := by
  obtain ⟨v, hv, hvs⟩ := hz
  have hsum : (u+v).1 = ((f+z : energyCarrier D) : Scalar g j) := by
    change u.1 + v.1 = (f : Scalar g j) + (z : Scalar g j)
    rw [hf, hvs]
  have hh := (((hP.2.2.2.2.2.2 _ (D.add_mem hu hv) (f+z) hsum).sub
    (hP.2.2.2.2.2.2 _ hu f hf)).sub (hP.2.2.2.2.2.2 _ hv z hvs)).div_const 2
  rw [weak_energy_add D hW u v hv e hweak, hf, hvs] at hh
  change Tendsto _ _ (𝓝 (2 * e * (inner ℂ f z).re / 2)) at hh
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := energyDefect_add (P s) (hP.2.2.2.1 s (le_of_lt hs)) f z
    dsimp only [energyDefect] at h
    linear_combination (s⁻¹ / 2) * h

end SFLean.Full.W.RESID303

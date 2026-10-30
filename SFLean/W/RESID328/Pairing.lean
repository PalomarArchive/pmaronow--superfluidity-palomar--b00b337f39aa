module

public import SFLean.W.RESID04.Fubini
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID328

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SigmaFinite μ]

theorem kernel_action_of_pairing (K : A → A → ℂ) (f : Lp ℂ 2 μ) (w : ℂ)
    (hi : ∀ u : Lp ℂ 2 μ, Integrable
      (fun Z : A × A => star (u Z.1) * K Z.1 Z.2 * f Z.2) (μ.prod μ))
    (he : ∀ u : Lp ℂ 2 μ,
      (∫ Z : A × A, star (u Z.1) * K Z.1 Z.2 * f Z.2 ∂μ.prod μ) =
        inner ℂ u (w • f)) :
    (fun x => ∫ y, K x y * f y ∂μ) =ᵐ[μ] fun x => w * f x := by
  let F := fun x => ∫ y, K x y * f y ∂μ
  have hloc (s : Set A) (hs : MeasurableSet s) (hμs : μ s < ⊤) :
      IntegrableOn F s μ ∧ (∫ x in s, F x ∂μ) = ∫ x in s, w * f x ∂μ := by
    let u : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
    let H := fun Z : A × A => star (u Z.1) * K Z.1 Z.2 * f Z.2
    have hF : (fun x => ∫ y, H (x,y) ∂μ) =ᵐ[μ] s.indicator F := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := hμs.ne) (c := (1 : ℂ))] with x hx
      change u x = _ at hx
      dsimp only [H]
      rw [hx]
      by_cases hxs : x ∈ s
      · simp only [indicator_of_mem hxs, star_one, one_mul]
        rfl
      · simp only [indicator_of_notMem hxs, star_zero, zero_mul, integral_zero]
    refine ⟨(integrable_indicator_iff hs).mp ((hi u).integral_prod_left.congr hF), ?_⟩
    calc
      _ = ∫ x, s.indicator F x ∂μ := (integral_indicator hs).symm
      _ = ∫ x, ∫ y, H (x,y) ∂μ ∂μ := integral_congr_ae hF.symm
      _ = ∫ Z, H Z ∂μ.prod μ := (integral_prod _ (hi u)).symm
      _ = inner ℂ u (w • f) := he u
      _ = ∫ x in s, w * f x ∂μ := by
        rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul w f)] with x hx
        simp only [RCLike.inner_apply, starRingEnd_apply, star_one, mul_one, hx,
          Pi.smul_apply, smul_eq_mul]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs => (hloc s hs hμs).1) ?_ (fun s hs hμs => (hloc s hs hμs).2)
  intro s _ hμs
  let _ : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
  exact (((Lp.memLp f).restrict s).const_mul w).integrable (by norm_num)

theorem row_coefficient_of_pairing (K : A → A → ℂ)
    (R : A → Lp ℂ 2 μ) (hR : ∀ᵐ x ∂μ, R x =ᵐ[μ] K x)
    (hreal : ∀ x y, star (K x y) = K x y)
    (f : Lp ℂ 2 μ) (w : ℂ)
    (hi : ∀ u : Lp ℂ 2 μ, Integrable
      (fun Z : A × A => star (u Z.1) * K Z.1 Z.2 * f Z.2) (μ.prod μ))
    (he : ∀ u : Lp ℂ 2 μ,
      (∫ Z : A × A, star (u Z.1) * K Z.1 Z.2 * f Z.2 ∂μ.prod μ) =
        inner ℂ u (w • f)) :
    ∀ᵐ x ∂μ, inner ℂ (R x) f = w * f x := by
  filter_upwards [hR, kernel_action_of_pairing K f w hi he] with x hx hact
  rw [← hact, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp only [RCLike.inner_apply, starRingEnd_apply, hy, hreal, mul_comm]

end SFLean.Full.W.RESID328

module

public import SFLean.Full.Normal.WeakNodes
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Fiber normalization as orthogonal projection in the complex L² space. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.NIX040

theorem nonnegative_memLp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable (fun x => φ x ^ 2) μ) : MemLp φ 2 μ := by
  have heq : (fun x => Real.sqrt (φ x ^ 2)) = φ := by
    funext x
    exact Real.sqrt_sq (hφ x)
  have hm : AEStronglyMeasurable φ μ := by
    rw [← heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).2 hi

theorem real_l2_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {g : α → ℂ} (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ)
    (hg : MemLp g 2 μ) :
    inner ℂ (hφ.toLp (fun x => (φ x : ℂ))) (hg.toLp g) =
      ∫ x, (φ x : ℂ) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

theorem complex_l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ).re := by
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp [hx, inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by rw [integral_complex_ofReal]; simp

theorem complex_projection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (φ g : E) (hunit : inner ℂ φ φ = 1) :
    inner ℂ φ (g - (inner ℂ φ g) • φ) = 0 ∧
      ‖g - (inner ℂ φ g) • φ‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have horth : inner ℂ φ (g - (inner ℂ φ g) • φ) = 0 := by
    rw [inner_sub_right, inner_smul_right, hunit, mul_one, sub_self]
  refine ⟨horth, ?_⟩
  have hp := @norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℂ _ _ _ _
    ((inner ℂ φ g) • φ) (g - (inner ℂ φ g) • φ) (by
      rw [inner_smul_left, horth, mul_zero])
  rw [add_sub_cancel] at hp
  nlinarith [sq_nonneg ‖(inner ℂ φ g) • φ‖]

theorem real_l2_unit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ)
    (hunit : (∫ x, φ x ^ 2 ∂μ) = 1) :
    inner ℂ (hφ.toLp (fun x => (φ x : ℂ)))
      (hφ.toLp (fun x => (φ x : ℂ))) = 1 := by
  rw [real_l2_inner hφ hφ]
  simp_rw [← Complex.ofReal_mul, ← pow_two]
  rw [integral_complex_ofReal, hunit, Complex.ofReal_one]

theorem l2_scaled_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ g d : α → ℂ} (hφ : MemLp φ 2 μ) (hg : MemLp g 2 μ)
    (hd : MemLp d 2 μ) (r c : ℂ)
    (heq : ∀ᵐ x ∂μ, r * d x = g x - φ x * c) :
    r • hd.toLp d = hg.toLp g - c • hφ.toLp φ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul r (hd.toLp d),
    Lp.coeFn_sub (hg.toLp g) (c • hφ.toLp φ),
    Lp.coeFn_smul c (hφ.toLp φ), hφ.coeFn_toLp, hg.coeFn_toLp,
    hd.coeFn_toLp, heq] with x hr hs hc hφx hgx hdx hx
  simp only [hr, hs, Pi.sub_apply, hc, Pi.smul_apply, smul_eq_mul, hgx, hdx, hφx]
  simpa only [mul_comm c] using hx

theorem projected_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {g d : α → ℂ} (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ)
    (hg : MemLp g 2 μ) (hd : MemLp d 2 μ) {r : ℝ} (hr : 0 < r)
    (hunit : (∫ x, φ x ^ 2 ∂μ) = 1)
    (hformula : ∀ᵐ x ∂μ, (r : ℂ) * d x = g x - (φ x : ℂ) *
      (∫ y, (φ y : ℂ) * g y ∂μ)) :
    (Integrable (fun x => (φ x : ℂ) * d x) μ ∧
      (∫ x, (φ x : ℂ) * d x ∂μ) = 0) ∧
    r ^ 2 * (∫ x, ‖d x‖ ^ 2 ∂μ) ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have heq := l2_scaled_sub hφ hg hd (r : ℂ) _ hformula
  rw [← real_l2_inner hφ hg] at heq
  have hp := complex_projection (hφ.toLp (fun x => (φ x : ℂ))) (hg.toLp g)
    (real_l2_unit hφ hunit)
  have horth : (r : ℂ) * inner ℂ (hφ.toLp (fun x => (φ x : ℂ))) (hd.toLp d) = 0 := by
    rw [← inner_smul_right, heq]
    exact hp.1
  have hzero := (mul_eq_zero.mp horth).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [real_l2_inner hφ hd] at hzero
  refine ⟨⟨hφ.integrable_mul hd, hzero⟩, ?_⟩
  have hb : ‖(r : ℂ) • hd.toLp d‖ ^ 2 ≤ ‖hg.toLp g‖ ^ 2 := by
    rw [heq]
    exact hp.2
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow, complex_l2_norm_sq hd, complex_l2_norm_sq hg] using hb

theorem scaled_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g d : α → ℂ} (hg : MemLp g 2 μ) (hd : MemLp d 2 μ)
    {r : ℝ} (hr : 0 < r) (hformula : ∀ᵐ x ∂μ, (r : ℂ) * d x = g x) :
    r ^ 2 * (∫ x, ‖d x‖ ^ 2 ∂μ) = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have heq : (r : ℂ) • hd.toLp d = hg.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (r : ℂ) (hd.toLp d), hd.coeFn_toLp,
      hg.coeFn_toLp, hformula] with x hs hd' hg' hx
    rw [hs, hg', Pi.smul_apply, hd', smul_eq_mul]
    exact hx
  have hn := congrArg (fun v : Lp ℂ 2 μ => ‖v‖ ^ 2) heq
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow, complex_l2_norm_sq hd, complex_l2_norm_sq hg] using hn

open SFLean.Full.Normal SFLean.Full.Operators

theorem NormalizationProjectionStatement_holds :
    SFLean.Full.Normal.NormalizationProjectionStatement := by
  intro hmass hnorm _hraw _hweak hformula _hreal _hsum n L a ha he
  filter_upwards [hformula n L a ha he] with X hX
  obtain ⟨hmem, hderiv⟩ := hX
  obtain ⟨hi, hunit, hpos⟩ := hnorm n L a ha he X
  have hφ : MemLp (fun y => (orbital n L a X y : ℂ)) 2 (singleLaw L) :=
    (nonnegative_memLp_two (fun y => (hpos y).1) hi).ofReal
  have hm : 0 < orbitalMass n L a X :=
    (sub_pos.mpr he).trans_le (hmass n L a ha he X).2.1
  have hr : 0 < Real.sqrt (orbitalMass n L a X) := Real.sqrt_pos.mpr hm
  refine ⟨hmem, ?_, ?_⟩
  · intro p
    have hp : p.1.succ ≠ 0 := Fin.succ_ne_zero _
    apply (projected_fiber hφ (hmem (p.1.succ, p.2)).1
      (hmem (p.1.succ, p.2)).2 hr hunit ?_).1
    filter_upwards [(hderiv (p.1.succ, p.2)).2] with y hy
    simpa only [hp, ↓reduceIte] using hy
  · intro p
    by_cases hp : p.1 = 0
    · apply (scaled_fiber (hmem p).1 (hmem p).2 hr ?_).le
      filter_upwards [(hderiv p).2] with y hy
      simpa only [hp, ↓reduceIte, mul_zero, sub_zero] using hy
    · apply (projected_fiber hφ (hmem p).1 (hmem p).2 hr hunit ?_).2
      filter_upwards [(hderiv p).2] with y hy
      simpa only [hp, ↓reduceIte] using hy

end SFLean.Full.W.NIX040

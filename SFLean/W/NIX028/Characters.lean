module

public import SFLean.Full.Normal.TrialNodes
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace SFLean.Full.W.NIX028

open SFLean.Full.Operators SFLean.Full.Normal

theorem character_eq_fourier_product (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    character L p y = ∏ c, fourier (p c) (y c) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  unfold character
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro c _
  rw [← AddCircle.coe_equivIco (p := L.val) (a := 0) (y := y c), fourier_coe_apply]
  congr 1
  simp [momentum, Complex.ofReal_div, Complex.ofReal_mul]
  ring

theorem character_lift_smooth (L : Length) (p : Fin 3 → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift 1 => character L p (project 1 L Y 0)) := by
  simp_rw [character_eq_fourier_product]
  apply contDiff_prod
  intro c _
  simp_rw [project, fourier_coe_apply]
  exact Complex.contDiff_exp.comp
    ((((contDiff_const.mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_apply_apply ℝ ℝ 0 c)) |>.div_const _)

theorem character_unit (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    ‖character L p y‖ = 1 := by
  simp [character, Complex.norm_exp]

theorem fourier_norm_sub_one_le (L : Length) (n : ℤ) (z : AddCircle L.val) :
    ‖fourier n z - 1‖ ≤ ‖(2 * Real.pi / L.val) * (n : ℝ)‖ * ‖z‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  let s : ℝ := t - (round (L.val⁻¹ * t) : ℝ) * L.val
  have hz : (((round (L.val⁻¹ * t) : ℝ) * L.val : ℝ) : AddCircle L.val) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  have hs : (s : AddCircle L.val) = (t : AddCircle L.val) := by
    change ((t - (round (L.val⁻¹ * t) : ℝ) * L.val : ℝ) : AddCircle L.val) = _
    rw [AddCircle.coe_sub, hz, sub_zero]
  calc
    ‖fourier n (t : AddCircle L.val) - 1‖ =
        ‖Complex.exp (Complex.I * (((2 * Real.pi / L.val) * n * s : ℝ) : ℂ)) - 1‖ := by
      rw [← hs, fourier_coe_apply]
      congr 3
      push_cast
      ring
    _ ≤ ‖(2 * Real.pi / L.val) * (n : ℝ) * s‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = ‖(2 * Real.pi / L.val) * (n : ℝ)‖ * ‖(t : AddCircle L.val)‖ := by
      rw [norm_mul, AddCircle.norm_eq]
      rfl

theorem fourier_add_argument (L : Length) (n : ℤ) (x y : AddCircle L.val) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_lipschitz (L : Length) (n : ℤ) :
    LipschitzWith ‖(2 * Real.pi / L.val) * (n : ℝ)‖₊
      (fourier n : AddCircle L.val → ℂ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have heq : fourier n x - fourier n y =
      (fourier n (x - y) - 1) * fourier n y := by
    rw [sub_mul, one_mul, ← fourier_add_argument, sub_add_cancel]
  rw [dist_eq_norm, heq, norm_mul]
  simp only [fourier_apply, Circle.norm_coe, mul_one]
  simpa only [fourier_apply, dist_eq_norm, coe_nnnorm] using
    fourier_norm_sub_one_le L n (x - y)

theorem unit_mul_lipschitz {α : Type*} [PseudoMetricSpace α] {f g : α → ℂ}
    {K C : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith C g)
    (hfu : ∀ x, ‖f x‖ = 1) (hgu : ∀ x, ‖g x‖ = 1) :
    LipschitzWith (K + C) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (f x * g x) (f y * g y) ≤
        dist (f x * g x) (f y * g x) + dist (f y * g x) (f y * g y) :=
      dist_triangle _ _ _
    _ = dist (f x) (f y) + dist (g x) (g y) := by
      simp only [dist_eq_norm, ← sub_mul, ← mul_sub, norm_mul, hfu, hgu, one_mul, mul_one]
    _ ≤ (K : ℝ) * dist x y + (C : ℝ) * dist x y :=
      add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)
    _ = ((K + C : ℝ≥0) : ℝ) * dist x y := by rw [NNReal.coe_add, add_mul]

theorem unit_product_lipschitz {α ι : Type*} [PseudoMetricSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (K : ι → ℝ≥0)
    (hu : ∀ i x, ‖f i x‖ = 1) (hf : ∀ i, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      apply unit_mul_lipschitz (hf i) ih (hu i)
      intro x
      simp [norm_prod, hu]

theorem character_lipschitz (L : Length) (p : Fin 3 → ℤ) :
    LipschitzWith (∑ c, ‖momentum L p c‖₊) (character L p) := by
  rw [show character L p = (fun y => ∏ c, fourier (p c) (y c)) from
    funext (character_eq_fourier_product L p)]
  apply unit_product_lipschitz
  · intro c y
    exact Circle.norm_coe _
  · intro c
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((fourier_lipschitz L (p c)).dist_le_mul (x c) (y c)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y c) (norm_nonneg _))

theorem CharacterRegularityStatement_holds : SFLean.Full.Normal.CharacterRegularityStatement := by
  intro L p
  exact ⟨character_lift_smooth L p, character_unit L p,
    ∑ c, ‖momentum L p c‖₊, character_lipschitz L p⟩

end SFLean.Full.W.NIX028

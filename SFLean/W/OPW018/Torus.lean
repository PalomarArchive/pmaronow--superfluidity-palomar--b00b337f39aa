module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW018

theorem covariant_add {N : ℕ} {L : Length} (ϑ : R3)
    (v w : TorusJet N L) (p : Direction N) :
    (-Complex.I) • gradient (v + w) p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar (v + w) =
      ((-Complex.I) • gradient v p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar v) +
      ((-Complex.I) • gradient w p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar w) := by
  change (-Complex.I) • (gradient v p + gradient w p) +
    ((ϑ p.2 / L.val : ℝ) : ℂ) • (scalar v + scalar w) = _
  simp only [smul_add]
  abel

theorem covariant_smul {N : ℕ} {L : Length} (ϑ : R3)
    (c : ℂ) (v : TorusJet N L) (p : Direction N) :
    (-Complex.I) • gradient (c • v) p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar (c • v) =
      c • ((-Complex.I) • gradient v p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar v) := by
  change (-Complex.I) • (c • gradient v p) +
    ((ϑ p.2 / L.val : ℝ) : ℂ) • (c • scalar v) = _
  simp only [smul_add, smul_smul, mul_comm c]

theorem TorusFormPairStatement_holds :
    SFLean.Full.Operators.TorusFormPairStatement := by
  intro N L a ϑ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _
    simp [twistedPair, twisted, inner_self_eq_norm_sq_to_K]
  · intro u _ v _
    simp [twistedPair, inner_conj_symm]
  · intro u _ v _ w _
    simp only [twistedPair, covariant_add, inner_add_right, Finset.sum_add_distrib]
  · intro c u _ v _
    simp only [twistedPair, covariant_smul, inner_smul_right, Finset.mul_sum]

theorem squared_norm_add_bound {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have hn := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem squared_norm_add_reverse_bound {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) : ‖x‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa using squared_norm_add_bound (x + y) (-y)

theorem twist_coefficient_sum (N : ℕ) (L : Length) (ϑ : R3) :
    (∑ p : Direction N, (ϑ p.2 / L.val) ^ 2) =
      (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 := by
  have ht : (∑ c : Fin 3, (ϑ c) ^ 2) = ‖ϑ‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) ϑ).symm
  simp only [Fintype.sum_prod_type, div_pow, ← Finset.sum_div, ht,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem twist_scalar_sum {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) :
    (∑ p : Direction N, ‖((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u‖ ^ 2) =
      (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2 := by
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.sum_mul, twist_coefficient_sum]

theorem TorusTwistComparisonStatement_holds :
    SFLean.Full.Operators.TorusTwistComparisonStatement := by
  intro N L ϑ u
  have hn (p : Direction N) : ‖(-Complex.I) • gradient u p‖ = ‖gradient u p‖ := by
    simp [norm_smul]
  constructor
  · have h := Finset.sum_le_sum fun (p : Direction N) (_ : p ∈ Finset.univ) =>
      squared_norm_add_bound ((-Complex.I) • gradient u p)
        (((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u)
    simp only [hn, Finset.sum_add_distrib, ← Finset.mul_sum, twist_scalar_sum] at h
    change twisted ϑ u ≤ 2 * kinetic u +
      2 * ((N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2) at h
    calc
      twisted ϑ u ≤ 2 * kinetic u +
        2 * ((N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2) := h
      _ = _ := by ring
  · have h := Finset.sum_le_sum fun (p : Direction N) (_ : p ∈ Finset.univ) =>
      squared_norm_add_reverse_bound ((-Complex.I) • gradient u p)
        (((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u)
    simp only [hn, Finset.sum_add_distrib, ← Finset.mul_sum, twist_scalar_sum] at h
    change kinetic u ≤ 2 * twisted ϑ u +
      2 * ((N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2) at h
    calc
      kinetic u ≤ 2 * twisted ϑ u +
        2 * ((N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2) := h
      _ = _ := by ring

theorem TorusClosedTwistTransferStatement_holds :
    SFLean.Full.Operators.TorusClosedTwistTransferStatement := by
  intro hcomp N L a hclosed ϑ
  obtain ⟨hc, hl, hi, _⟩ := hclosed
  let C : ℝ := 2 * (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨hc, hl, hi, 1 + C, 2, 2 + 2 * C, by norm_num, by positivity, ?_⟩
  intro u hu
  have hs := sq_nonneg ‖scalar u‖
  have hk : 0 ≤ kinetic u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ twisted ϑ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := jetNorm (H := TorusL2 N L) (ι := Direction N) u
  have hh := hcomp N L ϑ u
  change twisted ϑ u ≤ 2 * kinetic u + C * ‖scalar u‖ ^ 2 ∧
    kinetic u ≤ 2 * twisted ϑ u + C * ‖scalar u‖ ^ 2 at hh
  have hCs := mul_nonneg hC hs
  have hCk := mul_nonneg hC hk
  refine ⟨by nlinarith, ?_, ?_⟩ <;> nlinarith

end SFLean.Full.W.OPW018

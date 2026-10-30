module

public import SFLean.Full.Torus.Exposure
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem circle_grid_separation (L : Length) (J : ℕ) (hJ : 0 < J)
    (x y : Fin J) (hne : x ≠ y) :
    L.val / J ≤ dist (((x.val : ℝ) / J * L.val : ℝ) : AddCircle L.val)
      (((y.val : ℝ) / J * L.val : ℝ) : AddCircle L.val) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  wlog hxy : x.val < y.val generalizing x y
  · rw [dist_comm]
    exact this y x hne.symm (by have := Fin.val_ne_of_ne hne; omega)
  have hm : 0 < y.val - x.val := Nat.sub_pos_of_lt hxy
  have hmJ : y.val - x.val < J := (Nat.sub_le _ _).trans_lt y.isLt
  have hsub : (x.val : ℝ) / J * L.val - (y.val : ℝ) / J * L.val =
      -((y.val - x.val : ℕ) / (J : ℝ) * L.val) := by
    rw [Nat.cast_sub hxy.le]
    ring
  rw [dist_eq_norm, ← AddCircle.coe_sub, hsub, AddCircle.coe_neg, norm_neg,
    AddCircle.norm_div_natCast, Nat.mod_eq_of_lt hmJ]
  have hmin : 1 ≤ min (y.val - x.val) (J - (y.val - x.val)) := by omega
  have hminR : (1 : ℝ) ≤ (min (y.val - x.val) (J - (y.val - x.val)) : ℕ) :=
    by exact_mod_cast hmin
  calc
    L.val / J = L.val * (1 / J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hminR (Nat.cast_nonneg J)) L.property.le

theorem grid_allowed_nonempty (N : ℕ) (L : Length) (a : ℝ) (J : ℕ)
    (hJ : 0 < J) (hcard : N ≤ J^3) (ha : a < L.val / J) :
    (allowed N L a).Nonempty := by
  have hle : Fintype.card (Fin N) ≤ Fintype.card (Fin 3 → Fin J) := by
    simpa only [Fintype.card_fin, Fintype.card_fun] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let X : Configuration N L := fun i c => (((e i c).val : ℝ) / J * L.val : ℝ)
  refine ⟨X, fun i j hij => ?_⟩
  have hne : e i ≠ e j := fun he => hij (e.injective he)
  obtain ⟨c, hc⟩ : ∃ c, e i c ≠ e j c := Function.ne_iff.mp hne
  have hd := circle_grid_separation L J hJ (e i c) (e j c) hc
  have hs : dist (X i c) (X j c)^2 ≤ ∑ k, dist (X i k) (X j k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (dist (X i k) (X j k))) (Finset.mem_univ c)
  exact ha.trans_le (hd.trans ((Real.le_sqrt dist_nonneg
    (Finset.sum_nonneg fun k _ => sq_nonneg (dist (X i k) (X j k)))).2 hs))

theorem standing_r_pos (p : SlabParams) (hs : standing p) : 0 < r p := by
  have hα : 0 < p.α := by linarith [hs.1.1, hs.2.2.2.2.1.1]
  exact div_pos hα (lt_trans (by norm_num) hs.2.2.2.1)

theorem standing_grid (p : SlabParams) (hs : standing p) :
    ∃ J : ℕ, 0 < J ∧ p.N ≤ J^3 ∧ r p < (side p).val / J := by
  rcases hs with ⟨hsc,hN,hK,hD,hα,ht,hβ,hscales,hm,hM⟩
  have hDp : 0 < D p := by linarith
  have hr : 0 < r p := div_pos (by linarith [hsc.1, hα.1]) hDp
  dsimp only [localScales] at hscales
  rcases hscales with ⟨hτ,hu,hwin,hmesh,h60,hsep,hs0⟩
  have h60' := (div_le_iff₀ p.t.property).mp h60
  have hr30 : 30 * r p ≤ 1 := by
    have hmul : 30 * r p^2 ≤ r p * p.t.val := by linarith
    have hh : 30 * r p ≤ p.t.val := by nlinarith
    exact hh.trans ht
  have hrD : r p * D p = p.α := div_mul_cancel₀ _ hDp.ne'
  have hD30 : 30 ≤ D p := by
    have hh := mul_le_mul_of_nonneg_right hr30 hDp.le
    nlinarith [hsc.1, hα.1]
  let d : ℝ := D p ^ (1/3 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hDp _
  have hcube : d^3 = D p := by
    dsimp [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDp.le]
    norm_num
  have hd3 : 3 < d := by
    by_contra hh
    have hh' := pow_le_pow_left₀ hd.le (le_of_not_gt hh) 3
    norm_num at hh'
    linarith
  have hpow : D p ^ (-(1/3 : ℝ)) * d = 1 := by
    dsimp [d]
    rw [← Real.rpow_add hDp]
    norm_num
  have hrd : r p * d < 3/4 := by
    have hh := mul_lt_mul_of_pos_right hsep hd
    dsimp only [s0] at hh
    nlinarith [hsc.2.2.2.2.1.2]
  let n : ℕ := ⌈d⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr hd
  have hdn : d ≤ (n : ℝ) := Nat.le_ceil d
  have hnlt : (n : ℝ) < d + 1 := Nat.ceil_lt_add_one hd.le
  have hrn : r p * (n : ℝ) < 1 := by
    have hh := mul_lt_mul_of_pos_left hnlt hr
    have hh' : r p < 1/4 := by nlinarith
    nlinarith
  have hKp : 0 < (p.K.val : ℝ) := Nat.cast_pos.mpr p.K.property
  have hN_eq : (p.N : ℝ) = D p * (p.K.val : ℝ)^3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hKp.ne')).symm
  have hNc : (p.N : ℝ) ≤ ((p.K.val : ℝ) * (n : ℝ))^3 := by
    rw [hN_eq, mul_pow]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdn 3)
      (show 0 ≤ (p.K.val : ℝ)^3 by positivity)
    nlinarith
  refine ⟨p.K.val*n, Nat.mul_pos p.K.property hn, ?_, ?_⟩
  · exact_mod_cast hNc
  · apply (lt_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos p.K.property hn))).2
    change r p * ((p.K.val * n : ℕ) : ℝ) < (p.K.val : ℝ)
    rw [Nat.cast_mul]
    nlinarith [mul_lt_mul_of_pos_left hrn hKp]

theorem standing_allowed_nonempty (p : SlabParams) (hs : standing p) :
    (allowed p.N (side p) (r p)).Nonempty := by
  obtain ⟨J,hJ,hcard,ha⟩ := standing_grid p hs
  exact grid_allowed_nonempty p.N (side p) (r p) J hJ hcard ha

end SFLean.Full.W.LTX013

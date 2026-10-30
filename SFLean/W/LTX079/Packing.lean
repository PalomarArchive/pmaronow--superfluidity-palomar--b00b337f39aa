module

public import SFLean.Full.Torus.Targets
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.LTX079

open SFLean.Full.Defs.Paths

theorem circle_grid_gap_of_lt (L : Length) {n : ℕ} (hn : 0 < n)
    (i j : Fin n) (hij : i.val < j.val) :
    L.val / n ≤ dist ((i.val / (n : ℝ) * L.val : ℝ) : AddCircle L.val)
      ((j.val / (n : ℝ) * L.val : ℝ) : AddCircle L.val) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : (i.val : ℝ) / n * L.val - j.val / n * L.val =
      -((j.val - i.val : ℕ) / (n : ℝ) * L.val) := by
    rw [Nat.cast_sub hij.le]
    ring
  rw [dist_eq_norm, ← AddCircle.coe_sub, hsub, AddCircle.coe_neg, norm_neg]
  rw [@AddCircle.norm_div_natCast L.val ⟨L.property⟩ (j.val - i.val) n]
  have hdpos : 1 ≤ j.val - i.val := Nat.sub_pos_of_lt hij
  have hdlt : j.val - i.val < n := (Nat.sub_le _ _).trans_lt j.isLt
  rw [Nat.mod_eq_of_lt hdlt]
  have hmin : (1 : ℝ) ≤ min (j.val - i.val) (n - (j.val - i.val)) := by
    exact_mod_cast (le_min hdpos (Nat.sub_pos_of_lt hdlt))
  calc
    L.val / n = L.val * (1 / n) := by ring
    _ ≤ L.val * (min (j.val - i.val) (n - (j.val - i.val)) / n) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmin hnR.le) L.property.le

theorem circle_grid_gap (L : Length) {n : ℕ} (hn : 0 < n)
    (i j : Fin n) (hij : i ≠ j) :
    L.val / n ≤ dist ((i.val / (n : ℝ) * L.val : ℝ) : AddCircle L.val)
      ((j.val / (n : ℝ) * L.val : ℝ) : AddCircle L.val) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact circle_grid_gap_of_lt L hn i j h
  · rw [dist_comm]
    exact circle_grid_gap_of_lt L hn j i h

theorem coordinate_distance_le (L : Length) (x y : Torus L) (c : Fin 3) :
    dist (x c) (y c) ≤ torusDistance L x y := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (fun j _ => sq_nonneg (dist (x j) (y j))) (Finset.mem_univ c)

theorem allowed_nonempty_of_grid (N : ℕ) (L : Length) (a : ℝ)
    (n : ℕ) (hn : 0 < n) (hcard : N ≤ n ^ 3) (hgap : a < L.val / n) :
    (allowed N L a).Nonempty := by
  classical
  have hc : Fintype.card (Fin N) ≤ Fintype.card (Fin 3 → Fin n) := by
    simpa using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let X : Configuration N L := fun i c => ((e i c).val / (n : ℝ) * L.val : ℝ)
  refine ⟨X, ?_⟩
  intro i j hij
  have hne : e i ≠ e j := fun he => hij (e.injective he)
  obtain ⟨c, hc⟩ : ∃ c, e i c ≠ e j c := Function.ne_iff.mp hne
  exact hgap.trans_le ((circle_grid_gap L hn (e i c) (e j c) hc).trans
    (coordinate_distance_le L (X i) (X j) c))

theorem ScaledNonemptyStatement_holds : SFLean.Full.Torus.ScaledNonemptyStatement := by
  intro p hp
  obtain ⟨hsc, hN, hK, hD, hα, ht, hβ, hlocal, hm, hM⟩ := hp
  have hk : (0 : ℝ) < p.K.val := by exact_mod_cast p.K.property
  have hkLarge : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hK
  have hDp : 0 < SFLean.Full.Torus.D p := by linarith
  let q : ℝ := SFLean.Full.Torus.D p ^ (-(1 / 3 : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos hDp _
  have hqOne : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hqCube : q ^ 3 = (SFLean.Full.Torus.D p)⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDp.le]
    norm_num [Real.rpow_neg_one]
  let n : ℕ := ⌈(p.K.val : ℝ) / q⌉₊
  have hceil : (p.K.val : ℝ) / q ≤ n := Nat.le_ceil _
  have hnR : (0 : ℝ) < n := (div_pos hk hq).trans_le hceil
  have hn : 0 < n := by exact_mod_cast hnR
  have hceilUpper : (n : ℝ) < (p.K.val : ℝ) / q + 1 :=
    Nat.ceil_lt_add_one (div_pos hk hq).le
  have hroot : ((p.K.val : ℝ) / q) ^ 3 = p.N := by
    rw [div_pow, hqCube, div_inv_eq_mul]
    dsimp [SFLean.Full.Torus.D]
    field_simp
  have hcardR : (p.N : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [← hroot]
    exact pow_le_pow_left₀ (div_pos hk hq).le hceil 3
  have hcard : p.N ≤ n ^ 3 := by exact_mod_cast hcardR
  have hUpper : (n : ℝ) * q < (p.K.val : ℝ) + q := by
    have h := mul_lt_mul_of_pos_right hceilUpper hq
    simpa only [add_mul, div_mul_cancel₀ _ hq.ne', one_mul] using h
  have hgrid : 3 * q / 4 < (p.K.val : ℝ) / n := by
    apply (lt_div_iff₀ hnR).mpr
    nlinarith
  have hb : p.sc.b0 < 1 := hsc.2.2.2.2.1.2
  have hr : SFLean.Full.Torus.r p < 3 * q / 4 := by
    have hlocalGap := hlocal.2.2.2.2.2.1
    change SFLean.Full.Torus.r p < 3 * (p.sc.b0 * q) / 4 at hlocalGap
    have hbq : p.sc.b0 * q < q := (mul_lt_mul_of_pos_right hb hq).trans_eq (one_mul q)
    linarith
  refine ⟨hk, ?_⟩
  exact allowed_nonempty_of_grid p.N ⟨p.K.val, hk⟩ (SFLean.Full.Torus.r p)
    n hn hcard (hr.trans hgrid)

end SFLean.Full.W.LTX079

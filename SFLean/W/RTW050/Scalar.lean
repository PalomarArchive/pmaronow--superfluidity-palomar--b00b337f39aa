module

public import SFLean.Full.Routes.NominalNodes
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW050

def cyclic {K : ℕ} (a b : ZMod K) : ℕ := (a-b).valMinAbs.natAbs

theorem cyclic_eq {K : ℕ} [NeZero K] (a b : ZMod K) :
    cyclic a b = min (Nat.dist a.val b.val) (K - Nat.dist a.val b.val) := by
  rcases le_total b.val a.val with h | h
  · rw [cyclic, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h,
      Nat.dist_eq_sub_of_le_right h]
  · have he : a-b = -(b-a) := by abel
    rw [cyclic, he, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min,
      ZMod.val_sub h, Nat.dist_eq_sub_of_le h]

theorem cyclic_le_dist {K : ℕ} [NeZero K] (x y : Cell K) (i : Fin 3) :
    cyclic (x.coord i) (y.coord i) ≤ dist x y := by
  rw [cyclic_eq]
  cases K with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)

theorem residue_injective {K : ℕ} [NeZero K] :
    Function.Injective (fun s : Fin K => (s.val : ZMod K)) := by
  intro a b h
  apply Fin.ext
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
    using congrArg ZMod.val h

theorem scalar_ball_card {K : ℕ} [NeZero K] (a : ZMod K) (r : ℕ) :
    (Finset.univ.filter fun s : Fin K => cyclic a (s.val : ZMod K) ≤ r).card ≤ 2*r+1 := by
  let F := Finset.univ.filter fun s : Fin K => cyclic a (s.val : ZMod K) ≤ r
  have hc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun s : Fin K => (a-(s.val : ZMod K)).valMinAbs)
  · intro s hs
    have h : (a-(s.val : ZMod K)).valMinAbs.natAbs ≤ r :=
      (Finset.mem_filter.mp hs).2
    exact Finset.mem_Icc.mpr (by dsimp only; omega)
  · intro s _ t _ h
    exact residue_injective (sub_right_injective (ZMod.injective_valMinAbs h))

theorem scalar_shell_card {K : ℕ} [NeZero K] (a : ZMod K) (r : ℕ) :
    (Finset.univ.filter fun s : Fin K => cyclic a (s.val : ZMod K) = r).card ≤ 2 := by
  calc
    _ ≤ ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card := by
      apply Finset.card_le_card_of_injOn (fun s : Fin K => (a-(s.val : ZMod K)).valMinAbs)
      · intro s hs
        have h : (a-(s.val : ZMod K)).valMinAbs.natAbs = r :=
          (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        change (a-(s.val : ZMod K)).valMinAbs = (r : ℤ) ∨
          (a-(s.val : ZMod K)).valMinAbs = -(r : ℤ)
        have hh := Int.natCast_natAbs (a-(s.val : ZMod K)).valMinAbs
        rw [h] at hh
        rcases abs_cases (a-(s.val : ZMod K)).valMinAbs with hh1 | hh1 <;> omega
      · intro s _ t _ h
        exact residue_injective (sub_right_injective (ZMod.injective_valMinAbs h))
    _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)

theorem scalar_hard_sum {K : ℕ} [NeZero K] (a : ZMod K) (r : ℕ) :
    (∑ s : Fin K, if cyclic a (s.val : ZMod K) ≤ r then (1 : ℝ) else 0) ≤
      2*(r : ℝ)+1 := by
  have h : ((Finset.univ.filter fun s : Fin K => cyclic a (s.val : ZMod K) ≤ r).card : ℝ)
      ≤ 2*(r : ℝ)+1 := by exact_mod_cast scalar_ball_card a r
  simpa using h

theorem geometric_bound (Rc : ℕ) (hRc : 1 ≤ Rc) :
    (1 - Real.exp (-1/(Rc : ℝ)))⁻¹ ≤ (Rc : ℝ)+1 := by
  have hc : 0 < (Rc : ℝ) := by exact_mod_cast (show 0 < Rc by omega)
  have hq : 0 < Real.exp (-1/(Rc : ℝ)) := Real.exp_pos _
  have hprod : Real.exp (1/(Rc : ℝ)) * Real.exp (-1/(Rc : ℝ)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/(Rc : ℝ)))
    (show 0 ≤ Real.exp (-1/(Rc : ℝ)) * (Rc : ℝ) by positivity)
  have he : (1/(Rc : ℝ)+1) * (Real.exp (-1/(Rc : ℝ)) * (Rc : ℝ)) =
      Real.exp (-1/(Rc : ℝ)) * ((Rc : ℝ)+1) := by field_simp; ring
  rw [he, ← mul_assoc, hprod, one_mul] at hh
  have hd : 0 < 1 - Real.exp (-1/(Rc : ℝ)) := by
    have : Real.exp (-1/(Rc : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
    linarith
  rw [inv_eq_one_div, (div_le_iff₀ hd)]
  nlinarith

theorem scalar_soft_sum {K : ℕ} [NeZero K] (a : ZMod K) (Rc : ℕ) (hRc : 1 ≤ Rc) :
    (∑ s : Fin K, Real.exp (-(cyclic a (s.val : ZMod K) : ℝ)/Rc)) ≤
      2*((Rc : ℝ)+1) := by
  let q : ℝ := Real.exp (-1/(Rc : ℝ))
  let d : Fin K → ℕ := fun s => cyclic a (s.val : ZMod K)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have : 0 < (Rc : ℝ) := by exact_mod_cast (show 0 < Rc by omega)
    exact div_neg_of_neg_of_pos (by norm_num) this
  have he (s : Fin K) : Real.exp (-(cyclic a (s.val : ZMod K) : ℝ)/Rc) = q^(d s) := by
    dsimp [q, d]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  let T : Finset ℕ := Finset.univ.image d
  have hf := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin K))) (t := T) (g := d)
    (fun s hs => Finset.mem_image.mpr ⟨s, hs, rfl⟩) (fun s => q^(d s))
  rw [← hf]
  calc
    _ ≤ ∑ r ∈ T, 2*q^r := by
      apply Finset.sum_le_sum
      intro r _
      calc
        _ = ((Finset.univ.filter fun s : Fin K => d s = r).card : ℝ) * q^r := by
          rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2])]
          simp
        _ ≤ 2*q^r := mul_le_mul_of_nonneg_right (by
          exact_mod_cast scalar_shell_card a r) (pow_nonneg hq r)
    _ = 2 * ∑ r ∈ T, q^r := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' r : ℕ, q^r := by
      gcongr
      exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum T (fun _ _ => by positivity)
    _ = 2 * (1-q)⁻¹ := by rw [tsum_geometric_of_lt_one hq hq1]
    _ ≤ 2 * ((Rc : ℝ)+1) := by gcongr; exact geometric_bound Rc hRc

end SFLean.Full.W.RTW050

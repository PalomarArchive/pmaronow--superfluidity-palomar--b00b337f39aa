module

public import SFLean.W.RTW067.Geometry
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW067
open SFLean.Full.Routes

def lineWeight (Rc : ℕ) (z : ℤ) : ℝ := Real.exp (-(z.natAbs:ℝ)/(3*(Rc:ℝ)))

def lineMass (Rc : ℕ) : ℝ := ∑' z : ℤ, lineWeight Rc z

theorem lineWeight_summable (Rc : ℕ) (hRc : 1 ≤ Rc) : Summable (lineWeight Rc) := by
  have hp : 0 < (Rc:ℝ) := by exact_mod_cast hRc
  have hn : Summable (fun n : ℕ => lineWeight Rc n) := by
    convert (Real.summable_exp_nat_mul_iff.mpr (show -1/(3*(Rc:ℝ)) < 0 by
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity))) using 1
    funext n
    simp only [lineWeight, Int.natAbs_natCast]
    congr 1
    ring
  apply Summable.of_nat_of_neg_add_one hn
  simpa only [lineWeight, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr hn

theorem lineMass_nonneg (Rc : ℕ) : 0 ≤ lineMass Rc :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

theorem line_sum_bound (Rc M : ℕ) (hRc : 1 ≤ Rc) (a : ℤ) :
    (∑ r : Fin M, lineWeight Rc (a + (r.val:ℤ))) ≤ lineMass Rc := by
  have hi : Function.Injective (fun r : Fin M => a + (r.val:ℤ)) := by
    intro r t h
    apply Fin.ext
    exact_mod_cast (add_left_cancel h)
  simpa only [tsum_fintype, lineMass] using
    Summable.tsum_le_tsum_of_inj (g := lineWeight Rc)
      (fun r : Fin M => a + (r.val:ℤ)) hi
      (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl)
      (hasSum_fintype _).summable (lineWeight_summable Rc hRc)

theorem soft_kernel_le (Rc : ℕ) (hRc : 1 ≤ Rc) (z y : Vertex) :
    Real.exp (-(dist z y:ℝ)/Rc) ≤
      ∏ i : Fin 3, lineWeight Rc (intCoord z i-intCoord y i) := by
  have hp : 0 < (Rc:ℝ) := by exact_mod_cast hRc
  have hi (i : Fin 3) :
      ((intCoord z i - intCoord y i).natAbs : ℝ) ≤ (dist z y:ℝ) := by
    exact_mod_cast (Finset.le_sup (f := coordDist z y) (Finset.mem_univ i))
  simp only [lineWeight]
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Fin.sum_univ_three]
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  apply (le_of_sub_nonneg ?_)
  field_simp
  nlinarith

theorem soft_root_sum (Rc M : ℕ) (hRc : 1 ≤ Rc) (a : Fin 3 → ℤ) (y : Vertex) :
    (∑ r : Fin 3 → Fin M,
      Real.exp (-(dist (ofInt fun i => a i + (r i).val) y:ℝ)/Rc)) ≤ (lineMass Rc)^3 := by
  calc
    _ ≤ ∑ r : Fin 3 → Fin M,
        ∏ i : Fin 3, lineWeight Rc (a i + ((r i).val:ℤ) - intCoord y i) := by
      apply Finset.sum_le_sum
      intro r _
      exact soft_kernel_le Rc hRc _ _
    _ = ∏ i : Fin 3, ∑ r : Fin M,
        lineWeight Rc ((a i-intCoord y i) + (r.val:ℤ)) := by
      rw [Fintype.prod_sum]
      congr 1
      funext r
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    _ ≤ ∏ _i : Fin 3, lineMass Rc := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · intro i _
        exact line_sum_bound Rc M hRc _
    _ = _ := by simp

theorem hard_kernel_le (Rc D : ℕ) (hRc : 1 ≤ Rc) (z y : Vertex) :
    (if dist z y ≤ D then (1:ℝ) else 0) ≤
      Real.exp ((D:ℝ)/Rc) * Real.exp (-(dist z y:ℝ)/Rc) := by
  have hp : 0 < (Rc:ℝ) := by exact_mod_cast hRc
  split_ifs with h
  · rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hd : (dist z y:ℝ) ≤ D := by exact_mod_cast h
    rw [neg_div]
    linarith [div_le_div_of_nonneg_right hd hp.le]
  · positivity

theorem hardTest_nonneg (D : ℕ) (P : List Vertex) (z : Vertex) : 0 ≤ hardTest D P z := by
  unfold hardTest
  positivity

theorem softTest_bounds (Rc : ℕ) (P : List Vertex) (z : Vertex) :
    0 ≤ softTest Rc P z ∧ softTest Rc P z ≤ P.length := by
  induction P with
  | nil => simp [softTest]
  | cons y P ih =>
    simp only [softTest, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at *
    have he : Real.exp (-(dist z y:ℝ)/Rc) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    constructor
    · exact add_nonneg (Real.exp_pos _).le ih.1
    · linarith [Real.exp_pos (-(dist z y:ℝ)/Rc)]

theorem hardTest_le_length (D : ℕ) (P : List Vertex) (z : Vertex) :
    hardTest D P z ≤ P.length := by
  unfold hardTest
  exact_mod_cast List.length_filter_le (fun y => dist z y ≤ D) P

theorem hardTest_le_softTest (Rc D : ℕ) (hRc : 1 ≤ Rc) (P : List Vertex) (z : Vertex) :
    hardTest D P z ≤ Real.exp ((D:ℝ)/Rc) * softTest Rc P z := by
  induction P with
  | nil => simp [hardTest, softTest]
  | cons y P ih =>
    have hk := hard_kernel_le Rc D hRc z y
    by_cases hd : dist z y ≤ D <;>
      simp [hardTest, softTest, hd, mul_add] at * <;> linarith

theorem softTest_root_sum (Rc M : ℕ) (hRc : 1 ≤ Rc) (a : Fin 3 → ℤ) (P : List Vertex) :
    (∑ r : Fin 3 → Fin M, softTest Rc P (ofInt fun i => a i + (r i).val)) ≤
      P.length * (lineMass Rc)^3 := by
  induction P with
  | nil => simp [softTest]
  | cons y P ih =>
    simp only [softTest, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul] at *
    simpa only [one_mul, add_comm] using add_le_add (soft_root_sum Rc M hRc a y) ih

end SFLean.Full.W.RTW067

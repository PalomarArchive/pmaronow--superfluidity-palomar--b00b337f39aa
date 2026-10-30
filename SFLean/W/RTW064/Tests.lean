module

public import SFLean.W.RTW064.Metric
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW064

theorem hardTest_nonneg {K : ℕ} (R : ℕ) (Q : List (Cell K)) (x : Cell K) :
    0 ≤ hardTest R Q x := Nat.cast_nonneg _

theorem softTest_nonneg {K : ℕ} (Rc : ℕ) (Q : List (Cell K)) (x : Cell K) :
    0 ≤ softTest Rc Q x := by
  exact List.sum_nonneg (fun a ha => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact (Real.exp_pos _).le)

theorem hardTest_close {K : ℕ} (R : ℕ) (Q : List (Cell K)) (x b : Cell K)
    (hxb : dist x b ≤ 1) : hardTest R Q x ≤ hardTest (R+1) Q b := by
  have hdist (y : Cell K) (hy : dist x y ≤ R) : dist b y ≤ R+1 := by
    have h := dist_triangle b x y
    rw [dist_symm b x] at h
    omega
  unfold hardTest
  apply Nat.cast_le.mpr
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left (fun y _ hy => by
    simpa only [decide_eq_true_eq] using hdist y (by simpa using hy))

theorem softTest_close {K : ℕ} (Rc : ℕ) (hRc : 1 ≤ Rc)
    (Q : List (Cell K)) (x b : Cell K) (hxb : dist x b ≤ 1) :
    softTest Rc Q x ≤ Real.exp (1/(Rc : ℝ)) * softTest Rc Q b := by
  have hRc' : (0 : ℝ) < Rc := by exact_mod_cast (show 0 < Rc by omega)
  unfold softTest
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro y _
  have hd : (dist b y : ℝ) ≤ 1 + (dist x y : ℝ) := by
    have h := dist_triangle b x y
    rw [dist_symm b x] at h
    exact_mod_cast (h.trans (Nat.add_le_add_right hxb _))
  calc
    Real.exp (-(dist x y : ℝ)/Rc) ≤ Real.exp ((1-(dist b y : ℝ))/Rc) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hRc'.le)
    _ = Real.exp (1/(Rc : ℝ)) * Real.exp (-(dist b y : ℝ)/Rc) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem exp_foldl_min_le (Rc : ℕ) (_hRc : 1 ≤ Rc) (a : ℝ) (L : List ℝ) :
    Real.exp (-(L.foldl min a)/Rc) ≤
      Real.exp (-a/Rc) + (L.map fun d : ℝ => Real.exp (-d/Rc)).sum := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hm : Real.exp (-(min a b)/Rc) ≤
        Real.exp (-a/Rc) + Real.exp (-b/Rc) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    linarith [ih (min a b)]

theorem cast_list_eq_map (L : List ℕ) :
    ((do let a ← L; pure (a : ℝ)) : List ℝ) = L.map (fun a : ℕ => (a : ℝ)) := by
  change L.flatMap (fun a : ℕ => [(a : ℝ)]) = _
  exact List.map_eq_flatMap.symm

theorem softContact_le_sum {K : ℕ} (Rc : ℕ) (hRc : 1 ≤ Rc) (P Q : List (Cell K)) :
    softContact Rc P Q ≤ (P.map (softTest Rc Q)).sum := by
  cases Q with
  | nil =>
    change (0 : ℝ) ≤ (P.map (softTest Rc [])).sum
    exact List.sum_nonneg (fun a ha => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact softTest_nonneg _ _ _)
  | cons y Q =>
    unfold softContact
    simp only [List.cons_ne_nil, ite_false, cast_list_eq_map, List.map_map, Function.comp_def]
    apply List.sum_le_sum
    intro x _
    simpa [atCell, softTest, List.map_map, Function.comp_def] using
      exp_foldl_min_le Rc hRc (dist x y : ℝ) (Q.map (fun z => (dist x z : ℝ)))

theorem encounter_eq_sum {K : ℕ} (R : ℕ) (P Q : List (Cell K)) :
    (encounter R P Q : ℝ) = (P.map (hardTest R Q)).sum := by
  simp [encounter]
  rfl

end SFLean.Full.W.RTW064

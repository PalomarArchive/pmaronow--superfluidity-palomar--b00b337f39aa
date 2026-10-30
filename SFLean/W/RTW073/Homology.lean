module

public import SFLean.W.RTW073.CycleBasics
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW073

open SFLean.Full.Routes
open scoped Classical

def stepSum {K : ℕ} (P : List (Cell K)) (i : Fin 3) : ℤ :=
  ((edges P).map fun e => intCoord (stepDelta e.1 e.2) i).sum

theorem coordDist_one {K : ℕ} (hK : 3 ≤ K) (x y : Cell K) (i : Fin 3)
    (h : coordDist x y i = 1) :
    y.coord i = x.coord i + 1 ∨ x.coord i = y.coord i + 1 := by
  cases K with
  | zero => omega
  | succ k =>
    have hx := ZMod.val_lt (x.coord i)
    have hy := ZMod.val_lt (y.coord i)
    have h' : (y.coord i).val = (x.coord i).val + 1 ∨
        (x.coord i).val = (y.coord i).val + 1 ∨
        ((x.coord i).val = 0 ∧ (y.coord i).val = k) ∨
        ((y.coord i).val = 0 ∧ (x.coord i).val = k) := by
      simp only [coordDist] at h
      by_cases hxy : (x.coord i).val ≤ (y.coord i).val
      · rw [Nat.dist_eq_sub_of_le hxy] at h
        omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le
          (by omega : (y.coord i).val ≤ (x.coord i).val)] at h
        omega
    have hcast (z : Cell (k+1)) : ((z.coord i).val : ZMod (k+1)) = z.coord i :=
      ZMod.natCast_zmod_val _
    rcases h' with h' | h' | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · left
      simpa only [Nat.cast_add, Nat.cast_one, hcast] using
        congrArg (fun a : ℕ => (a : ZMod (k+1))) h'
    · right
      simpa only [Nat.cast_add, Nat.cast_one, hcast] using
        congrArg (fun a : ℕ => (a : ZMod (k+1))) h'
    · right
      rw [← hcast x, ← hcast y, ha, hb, Nat.cast_zero]
      simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_self (k+1)).symm
    · left
      rw [← hcast x, ← hcast y, ha, hb, Nat.cast_zero]
      simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_self (k+1)).symm

theorem zmod_small_ne_zero (K n : ℕ) (hpos : 0 < n) (hn : n < K) :
    (n : ZMod K) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  simp only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hn] at hv
  omega

theorem not_both_steps {K : ℕ} (hK : 3 ≤ K) (a b : ZMod K)
    (hu : b = a+1) (hv : a = b+1) : False := by
  have hh : a + 0 = a + 2 := by
    calc
      a + 0 = a := add_zero a
      _ = b+1 := hv
      _ = (a+1)+1 := congrArg (fun z => z+1) hu
      _ = a+2 := by ring
  exact zmod_small_ne_zero K 2 (by omega) (by omega) (add_left_cancel hh).symm

theorem step_cast {K : ℕ} (hK : 3 ≤ K) (x y : Cell K) (i : Fin 3)
    (hf : face x y) :
    (intCoord (stepDelta x y) i : ZMod K) = y.coord i - x.coord i := by
  have hK0 : K ≠ 0 := by omega
  have h1 : (1 : ZMod K) ≠ 0 := by
    simpa only [Nat.cast_one] using zmod_small_ne_zero K 1 (by omega) (by omega)
  obtain ⟨j, hj, ho⟩ := hf
  have hxy : y.coord i = x.coord i ∨ y.coord i = x.coord i+1 ∨
      x.coord i = y.coord i+1 := by
    by_cases hij : i = j
    · subst i
      exact Or.inr (coordDist_one hK x y j hj)
    · exact Or.inl (ho i hij).symm
  simp only [stepDelta, ite_eq_right hK0, intCoord]
  change (((if y.coord i = x.coord i+1 then 1 else
    if x.coord i = y.coord i+1 then -1 else 0) : ℤ) : ZMod K) = y.coord i-x.coord i
  rcases hxy with he | hu | hv
  · have hn : ¬ x.coord i = x.coord i+1 := by
      intro hh
      have hh' := congrArg (fun z => z-x.coord i) hh
      exact h1 (by simpa using hh'.symm)
    have hnu : ¬ y.coord i = x.coord i+1 := by simpa only [he] using hn
    have hnv : ¬ x.coord i = y.coord i+1 := by simpa only [he] using hn
    rw [ite_eq_right hnu, ite_eq_right hnv]
    simp [he]
  · rw [ite_eq_left hu]
    simp [hu]
  · have hnu : ¬ y.coord i = x.coord i+1 := fun hu => not_both_steps hK _ _ hu hv
    rw [ite_eq_right hnu, ite_eq_left hv]
    simp [hv]

theorem sum_map_sub {K : ℕ} {α : Type} (L : List α) (f g : α → ZMod K) :
    (L.map fun a => f a-g a).sum = (L.map f).sum-(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem edge_difference_sum {K : ℕ} (P : List (Cell K)) (f : Cell K → ZMod K) :
    ((edges P).map fun e => f e.2-f e.1).sum = 0 := by
  have hfst : ((edges P).map fun e => f e.1) = P.map f := by
    simpa only [List.map_map, Function.comp_def, edges_eq_zip_rotate] using
      congrArg (List.map f) (List.map_fst_zip (l₁ := P) (l₂ := P.rotate 1) (by simp))
  have hsnd : ((edges P).map fun e => f e.2) = (P.rotate 1).map f := by
    simpa only [List.map_map, Function.comp_def, edges_eq_zip_rotate] using
      congrArg (List.map f) (List.map_snd_zip (l₁ := P) (l₂ := P.rotate 1) (by simp))
  rw [sum_map_sub, hfst, hsnd, ((P.rotate_perm 1).map f).sum_eq, sub_self]

theorem stepSum_cast_zero {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hP : closed P) (i : Fin 3) : (stepSum P i : ZMod K) = 0 := by
  unfold stepSum
  rw [Int.cast_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left (fun e he => step_cast hK e.1 e.2 i
    ((closed_iff_edges P).mp hP e he))]
  exact edge_difference_sum P (fun z => z.coord i)

theorem period_dvd_stepSum {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hP : closed P) (i : Fin 3) : (K : ℤ) ∣ stepSum P i := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (stepSum_cast_zero hK P hP i)

theorem stepSum_cycles {K : ℕ} (P : List (Cell K)) (hP : closed P) (i : Fin 3) :
    stepSum P i = ((cycles P).map fun c => stepSum c i).sum := by
  have h := ((cycles_partition P hP).1.map
    (fun e => intCoord (stepDelta e.1 e.2) i)).sum_eq
  simpa [stepSum, List.flatMap, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def] using h.symm

theorem homology_cycles {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hP : closed P) (i : Fin 3) :
    homology P i = ((cycles P).map fun c => homology c i).sum := by
  have h0 : K ≠ 0 := by omega
  have hc (c : List (Cell K)) (hc : c ∈ cycles P) : (K : ℤ) ∣ stepSum c i :=
    period_dvd_stepSum hK c ((cycles_partition P hP).2.1 c hc).1 i
  simp only [homology, ite_eq_right h0]
  change stepSum P i / (K : ℤ) = ((cycles P).map fun c => stepSum c i / (K : ℤ)).sum
  rw [stepSum_cycles P hP i]
  generalize he : cycles P = cs at ⊢ hc
  clear he
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_ediv_of_dvd_left (hc c (by simp))]
    rw [ih (fun d hd => hc d (by simp [hd]))]

theorem step_opposite {K : ℕ} (hK : 3 ≤ K) (x y : Cell K) (i : Fin 3) :
    intCoord (stepDelta x y) i + intCoord (stepDelta y x) i = 0 := by
  have h0 : K ≠ 0 := by omega
  simp only [stepDelta, ite_eq_right h0, intCoord]
  by_cases hu : y.coord i = x.coord i+1
  · have hv : ¬ x.coord i = y.coord i+1 := fun hv => not_both_steps hK _ _ hu hv
    simp only [ite_eq_left hu, ite_eq_right hv]
    rfl
  · by_cases hv : x.coord i = y.coord i+1
    · simp only [ite_eq_right hu, ite_eq_left hv]
      rfl
    · simp only [ite_eq_right hu, ite_eq_right hv]
      rfl

theorem homology_two {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hl : P.length = 2) (i : Fin 3) : homology P i = 0 := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  have hs : stepSum [x,y] i = 0 := by
    simpa [stepSum, edges] using step_opposite hK x y i
  have h0 : K ≠ 0 := by omega
  simp only [homology, ite_eq_right h0]
  change stepSum [x,y] i / (K : ℤ) = 0
  rw [hs, Int.zero_ediv]

end SFLean.Full.W.RTW073

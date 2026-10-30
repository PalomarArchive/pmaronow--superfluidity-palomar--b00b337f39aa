module

public import SFLean.W.RTW022.CycleEdges
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SFLean.Full.W.RTW022

open SFLean.Full.Routes

theorem edges_rotate {K : ℕ} (P : List (Cell K)) :
    edges P = P.zip (P.rotate 1) := by
  cases P <;> simp [edges]

theorem edge_face {K : ℕ} {P : List (Cell K)} (hc : closed P)
    {e : Cell K × Cell K} (he : e ∈ edges P) : face e.1 e.2 := by
  rw [edges_rotate] at he
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp he
  have hnp : n < P.length := by simpa using hn
  rw [← he]
  simp only [List.getElem_zip, List.getElem_rotate]
  have hm : (n+1) % P.length < P.length := Nat.mod_lt _ (by omega)
  simpa only [atCell, List.getElem?_eq_getElem hnp,
    List.getElem?_eq_getElem hm, Option.getD_some] using hc n hnp

theorem sum_zip_difference {α A : Type*} [AddCommGroup A] (g : α → A)
    (P Q : List α) (hl : P.length = Q.length) :
    ((P.zip Q).map fun e => g e.2 - g e.1).sum = (Q.map g).sum - (P.map g).sum := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all
  | cons x P ih =>
    cases Q with
    | nil => simp at hl
    | cons y Q =>
      have hlen : P.length = Q.length := by simpa using hl
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih Q hlen]
      abel

theorem edge_sum_difference {K : ℕ} {A : Type*} [AddCommGroup A]
    (g : Cell K → A) (P : List (Cell K)) :
    ((edges P).map fun e => g e.2 - g e.1).sum = 0 := by
  rw [edges_rotate, sum_zip_difference g P (P.rotate 1) (by simp)]
  rw [((List.rotate_perm P 1).map g).sum_eq, sub_self]

theorem periodic_unit_step (k : ℕ) (x y : ZMod (k+1))
    (hd : min (Nat.dist x.val y.val) (k+1-Nat.dist x.val y.val) = 1) :
    y = x+1 ∨ x = y+1 := by
  have hx := x.val_lt
  have hy := y.val_lt
  have hcases : x.val+1 = y.val ∨ y.val+1 = x.val ∨
      (x.val = 0 ∧ y.val+1 = k+1) ∨ (y.val = 0 ∧ x.val+1 = k+1) := by
    unfold Nat.dist at hd
    omega
  rcases hcases with h | h | ⟨hx0, hyK⟩ | ⟨hy0, hxK⟩
  · left
    have he := congrArg (fun n : ℕ => (n : ZMod (k+1))) h
    simpa using he.symm
  · right
    have he := congrArg (fun n : ℕ => (n : ZMod (k+1))) h
    simpa using he.symm
  · right
    have he := congrArg (fun n : ℕ => (n : ZMod (k+1))) hyK
    have hz : x = 0 := by apply ZMod.val_injective (k+1); simpa using hx0
    simpa [hz] using he.symm
  · left
    have he := congrArg (fun n : ℕ => (n : ZMod (k+1))) hxK
    have hz : y = 0 := by apply ZMod.val_injective (k+1); simpa using hy0
    simpa [hz] using he.symm

theorem face_step_cast {K : ℕ} (hK : 3 ≤ K) {x y : Cell K}
    (hf : face x y) (i : Fin 3) :
    (intCoord (stepDelta x y) i : ZMod K) = y.coord i - x.coord i := by
  cases K with
  | zero => omega
  | succ k =>
    let : Fact (1 < k+1) := ⟨by omega⟩
    have hd : intCoord (stepDelta x y) i =
        (if y.coord i = x.coord i+1 then (1 : ℤ) else
        if x.coord i = y.coord i+1 then -1 else 0) := rfl
    rw [hd]
    obtain ⟨j, hj, hr⟩ := hf
    by_cases hi : i = j
    · subst j
      obtain h | h := periodic_unit_step k (x.coord i) (y.coord i) hj
      · simp [h]
      · split_ifs with hh
        · rw [hh]; simp
        · rw [h]; simp
    · have he := hr i hi
      simp [he]

theorem step_sum_divisible {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hf : ∀ e ∈ edges P, face e.1 e.2) (i : Fin 3) :
    (K : ℤ) ∣ ((edges P).map fun e => intCoord (stepDelta e.1 e.2) i).sum := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp
  rw [Int.cast_list_sum, List.map_map]
  have he : (edges P).map (fun e => (intCoord (stepDelta e.1 e.2) i : ZMod K)) =
      (edges P).map (fun e => e.2.coord i - e.1.coord i) := by
    apply List.map_congr_left
    intro e he
    exact face_step_cast hK (hf e he) i
  change ((edges P).map (fun e => (intCoord (stepDelta e.1 e.2) i : ZMod K))).sum = 0
  rw [he]
  exact edge_sum_difference (fun x => x.coord i) P

theorem step_reverse {K : ℕ} (hK : 3 ≤ K) (x y : Cell K) (i : Fin 3) :
    intCoord (stepDelta x y) i + intCoord (stepDelta y x) i = 0 := by
  have hno : ¬(y.coord i = x.coord i+1 ∧ x.coord i = y.coord i+1) := by
    rintro ⟨h1, h2⟩
    have hz : (1 : ZMod K)+1 = 0 := by
      apply add_left_cancel (a := x.coord i)
      calc
        x.coord i + (1+1) = (x.coord i+1)+1 := (add_assoc _ _ _).symm
        _ = y.coord i+1 := by rw [← h1]
        _ = x.coord i+0 := by rw [← h2, add_zero]
    have htwo : (2 : ZMod K) = 0 := by convert hz using 1; ring
    have hv := congrArg ZMod.val htwo
    have hval : (2 : ZMod K).val = 2 :=
      ZMod.val_ofNat_of_lt (n := K) (a := 2) (by omega)
    rw [hval, ZMod.val_zero] at hv
    omega
  have hd : intCoord (stepDelta x y) i =
      (if y.coord i = x.coord i+1 then (1 : ℤ) else
      if x.coord i = y.coord i+1 then -1 else 0) := by
    simp only [stepDelta, show K ≠ 0 by omega, ite_false, intCoord]
    rfl
  have hd' : intCoord (stepDelta y x) i =
      (if x.coord i = y.coord i+1 then (1 : ℤ) else
      if y.coord i = x.coord i+1 then -1 else 0) := by
    simp only [stepDelta, show K ≠ 0 by omega, ite_false, intCoord]
    rfl
  rw [hd, hd']
  by_cases h1 : y.coord i = x.coord i+1
  · have h2 : ¬x.coord i = y.coord i+1 := fun h => hno ⟨h1,h⟩
    simp only [ite_eq_left h1, ite_eq_right h2]
    norm_num
  · by_cases h2 : x.coord i = y.coord i+1
    · simp only [ite_eq_right h1, ite_eq_left h2]
      norm_num
    · simp only [ite_eq_right h1, ite_eq_right h2]
      norm_num

theorem area_two (x y : Vertex) (hf : face x y) : area [x,y] = 0 := by
  obtain ⟨i, _, hr⟩ := hf
  by_cases hi : (0 : Fin 3) = i
  · have h1 := hr 1 (by omega : (1 : Fin 3) ≠ i)
    simp [area, edges, intCoord, h1]
  · have h0 := hr 0 hi
    simp only [area, edges, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, intCoord]
    rw [h0]
    ring

end SFLean.Full.W.RTW022

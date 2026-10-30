module

public import SFLean.Full.Routes.Splits
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

namespace SFLean.Full.W.RTW087

open SFLean.Full.Routes

theorem stepDelta_natAbs_le_one {K : ℕ} (hK : K ≠ 0)
    (x y : Cell K) (i : Fin 3) : (intCoord (stepDelta x y) i).natAbs ≤ 1 := by
  simp only [stepDelta, hK, ↓reduceIte, intCoord]
  split_ifs <;> norm_num

theorem coordDist_one_cases (k : ℕ) (x y : Cell (k+1)) (i : Fin 3)
    (h : coordDist x y i = 1) :
    y.coord i = x.coord i + 1 ∨ x.coord i = y.coord i + 1 := by
  have hx := ZMod.val_lt (x.coord i)
  have hy := ZMod.val_lt (y.coord i)
  simp only [coordDist, Nat.dist] at h
  have hs : (x.coord i).val + 1 = (y.coord i).val ∨
      (y.coord i).val + 1 = (x.coord i).val ∨
      ((x.coord i).val = 0 ∧ (y.coord i).val = k) ∨
      ((y.coord i).val = 0 ∧ (x.coord i).val = k) := by omega
  have hwrap : (0 : ZMod (k+1)) = (k : ZMod (k+1)) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_self (k+1)).symm
  rcases hs with h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    simpa using (congrArg (fun n : ℕ => (n : ZMod (k+1))) h).symm
  · right
    simpa using (congrArg (fun n : ℕ => (n : ZMod (k+1))) h).symm
  · right
    have hx0 : x.coord i = 0 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod (k+1))) h₁
    have hyk : y.coord i = (k : ZMod (k+1)) := by
      simpa using congrArg (fun n : ℕ => (n : ZMod (k+1))) h₂
    simpa only [hx0,hyk] using hwrap
  · left
    have hy0 : y.coord i = 0 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod (k+1))) h₁
    have hxk : x.coord i = (k : ZMod (k+1)) := by
      simpa using congrArg (fun n : ℕ => (n : ZMod (k+1))) h₂
    simpa only [hy0,hxk] using hwrap

theorem stepDelta_cast {K : ℕ} (hK : K ≠ 0)
    (x y : Cell K) (hf : face x y) (i : Fin 3) :
    (intCoord (stepDelta x y) i : ZMod K) = y.coord i - x.coord i := by
  have hc : x.coord i = y.coord i ∨ y.coord i = x.coord i + 1 ∨
      x.coord i = y.coord i + 1 := by
    obtain ⟨j,hj,hr⟩ := hf
    by_cases hij : i = j
    · subst j
      right
      cases K with
      | zero => exact (hK rfl).elim
      | succ k => exact coordDist_one_cases k x y i hj
    · exact Or.inl (hr i hij)
  simp only [stepDelta, hK, ↓reduceIte, intCoord]
  change ((if y.coord i = x.coord i + 1 then 1 else
    if x.coord i = y.coord i + 1 then -1 else 0 : ℤ) : ZMod K) = _
  split_ifs with hp hm
  · simp only [Int.cast_one]
    rw [hp]
    abel
  · simp only [Int.cast_neg, Int.cast_one]
    rw [hm]
    abel
  · rcases hc with he | he | he
    · simp [he]
    · exact (hp he).elim
    · exact (hm he).elim

theorem edges_eq_zip_rotate {K : ℕ} (P : List (Cell K)) :
    edges P = P.zip (P.rotate 1) := by
  cases P <;> simp [edges]

theorem edges_length {K : ℕ} (P : List (Cell K)) :
    (edges P).length = P.length := by
  simp [edges_eq_zip_rotate]

theorem face_of_mem_edges {K : ℕ} (P : List (Cell K)) (hc : closed P)
    (e : Cell K × Cell K) (he : e ∈ edges P) : face e.1 e.2 := by
  rw [edges_eq_zip_rotate] at he
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp he
  have hnP : n < P.length := by simpa using hn
  have hmod : (n+1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hnP)
  have hf := hc n hnP
  simp only [atCell, List.getElem?_eq_getElem hnP, List.getElem?_eq_getElem hmod,
    Option.getD_some] at hf
  simpa only [List.getElem_zip, List.getElem_rotate] using hf

theorem edges_coord_sum {K : ℕ} (P : List (Cell K)) (i : Fin 3) :
    ((edges P).map fun e => e.2.coord i - e.1.coord i).sum = 0 := by
  rw [edges_eq_zip_rotate, List.sum_hom₂ _ (· - ·) (by intros; abel) (by simp)]
  have hlen : P.length = (P.rotate 1).length := by simp
  have hfst : ((P.zip (P.rotate 1)).map fun e => e.1.coord i) =
      P.map (fun x => x.coord i) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun x : Cell K => x.coord i)) (List.map_fst_zip hlen.le)
  have hsnd : ((P.zip (P.rotate 1)).map fun e => e.2.coord i) =
      (P.rotate 1).map (fun x => x.coord i) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun x : Cell K => x.coord i)) (List.map_snd_zip hlen.ge)
  rw [hfst,hsnd]
  exact sub_eq_zero.mpr (((List.rotate_perm P 1).map (fun x => x.coord i)).sum_eq)

theorem period_dvd_stepDelta_sum {K : ℕ} (hK : K ≠ 0)
    (P : List (Cell K)) (hc : closed P) (i : Fin 3) :
    (K : ℤ) ∣ ((edges P).map fun e => intCoord (stepDelta e.1 e.2) i).sum := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp
  rw [Int.cast_list_sum, List.map_map]
  calc
    _ = ((edges P).map fun e => e.2.coord i - e.1.coord i).sum := by
      congr 1
      apply List.map_congr_left
      intro e he
      exact stepDelta_cast hK e.1 e.2 (face_of_mem_edges P hc e he) i
    _ = 0 := edges_coord_sum P i

theorem stepDelta_sum_natAbs_le_length {K : ℕ} (hK : K ≠ 0)
    (E : List (Cell K × Cell K)) (i : Fin 3) :
    ((E.map fun e => intCoord (stepDelta e.1 e.2) i).sum).natAbs ≤ E.length := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    exact (Int.natAbs_add_le _ _).trans (by
      have he := stepDelta_natAbs_le_one hK e.1 e.2 i
      omega)

theorem HomologyLengthStatement_holds : SFLean.Full.Routes.HomologyLengthStatement := by
  intro K hK P hc
  have hK0 : K ≠ 0 := by omega
  have he : (K : ℤ) * homology P 0 =
      ((edges P).map fun e => intCoord (stepDelta e.1 e.2) 0).sum := by
    simp only [homology, hK0, ↓reduceIte]
    exact Int.mul_ediv_cancel' (period_dvd_stepDelta_sum hK0 P hc 0)
  have hnorm := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnorm
  rw [hnorm]
  exact (stepDelta_sum_natAbs_le_length hK0 (edges P) 0).trans_eq (edges_length P)

end SFLean.Full.W.RTW087

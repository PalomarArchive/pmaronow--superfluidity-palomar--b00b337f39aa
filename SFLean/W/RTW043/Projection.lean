module

public import SFLean.W.RTW043.Refinement

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW043

open SFLean.Full.Routes

theorem projected_scalar (K : ℕ) (hK : 3 ≤ K) (a b : ℤ)
    (h : b-a = -1 ∨ b-a = 0 ∨ b-a = 1) :
    (if (b : ZMod K) = (a : ZMod K) + 1 then (1 : ℤ) else
      if (a : ZMod K) = (b : ZMod K) + 1 then -1 else 0) = b-a := by
  have h1 : (1 : ZMod K) ≠ 0 := by
    intro he
    have hd : K ∣ 1 := (ZMod.natCast_eq_zero_iff 1 K).mp (by simpa using he)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  have h2 : (2 : ZMod K) ≠ 0 := by
    intro he
    have hd : K ∣ 2 := (ZMod.natCast_eq_zero_iff 2 K).mp (by simpa using he)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  rcases h with h | h | h
  · have hab : a = b + 1 := by omega
    have hn : ¬(b : ZMod K) = (b : ZMod K) + 1 + 1 := by
      intro he
      apply h2
      linear_combination -he
    simp [hab, Int.cast_add, hn]
  · have hab : b = a := by omega
    subst b
    have hn : ¬(a : ZMod K) = (a : ZMod K) + 1 := by
      intro he
      apply h1
      linear_combination -he
    simp [hn]
  · have hab : b = a+1 := by omega
    simp [hab, Int.cast_add]

theorem projected_step (K : ℕ) (hK : 3 ≤ K) (x y : Vertex) (h : smallStep x y)
    (i : Fin 3) :
    intCoord (stepDelta (project K x) (project K y)) i = intCoord y i - intCoord x i := by
  have hK0 : K ≠ 0 := by omega
  unfold stepDelta
  rw [ite_eq_right hK0]
  change (if (intCoord y i : ZMod K) = (intCoord x i : ZMod K) + 1 then (1 : ℤ) else
    if (intCoord x i : ZMod K) = (intCoord y i : ZMod K) + 1 then -1 else 0) = _
  exact projected_scalar K hK (intCoord x i) (intCoord y i) (h i)

def openSum {A : Type*} (f : A → A → ℤ) (P : List A) : ℤ :=
  ((P.zip P.tail).map fun e => f e.1 e.2).sum

theorem openSum_nil {A : Type*} (f : A → A → ℤ) : openSum f [] = 0 := rfl

theorem openSum_singleton {A : Type*} (f : A → A → ℤ) (a : A) :
    openSum f [a] = 0 := rfl

theorem openSum_cons_cons {A : Type*} (f : A → A → ℤ) (a b : A) (P : List A) :
    openSum f (a :: b :: P) = f a b + openSum f (b :: P) := rfl

theorem openSum_telescope {A : Type*} (f : A → A → ℤ) (p : A → ℤ)
    (W : List A) (a b : A)
    (h : W.IsChain (fun x y => f x y = p y - p x))
    (hh : W.head? = some a) (hl : W.getLast? = some b) :
    openSum f W = p b - p a := by
  induction W generalizing a with
  | nil => simp at hh
  | cons x P ih =>
    have hx : x = a := by simpa using hh
    subst a
    cases P with
    | nil =>
      have hb : x = b := by simpa using hl
      subst b
      simp [openSum_singleton]
    | cons y P =>
      obtain ⟨hxy, hP⟩ := List.isChain_cons_cons.mp h
      rw [openSum_cons_cons, hxy, ih y hP rfl (by simpa using hl)]
      omega

theorem zip_append_one {A B : Type*} (P : List A) (Q : List B) (x : A)
    (h : Q.length ≤ P.length) : (P ++ [x]).zip Q = P.zip Q := by
  induction P generalizing Q with
  | nil =>
    have hQ : Q = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [hQ]
  | cons a P ih =>
    cases Q with
    | nil => simp
    | cons b Q =>
      simp only [List.cons_append, List.zip_cons_cons]
      rw [ih Q (by simpa using h)]

theorem cyclic_openSum {K : ℕ} (f : Cell K → Cell K → ℤ) (P : List (Cell K))
    (a : Cell K) (hh : P.head? = some a) :
    ((edges P).map fun e => f e.1 e.2).sum = openSum f (P ++ [a]) := by
  obtain ⟨Q, rfl⟩ := List.head?_eq_some_iff.mp hh
  change (((a :: Q).zip (Q ++ [a])).map fun e => f e.1 e.2).sum =
    ((((a :: Q) ++ [a]).zip (Q ++ [a])).map fun e => f e.1 e.2).sum
  rw [zip_append_one (a :: Q) (Q ++ [a]) a (by simp)]

theorem openSum_map {A B : Type*} (f : B → B → ℤ) (g : A → B) (P : List A) :
    openSum f (P.map g) = openSum (fun x y => f (g x) (g y)) P := by
  unfold openSum
  rw [← List.map_tail, List.zip_map, List.map_map]
  rfl

theorem projection_sum (K : ℕ) (hK : 3 ≤ K) (W : List Vertex)
    (a b : Vertex) (hc : W.IsChain smallStep) (hh : W.head? = some a)
    (hl : W.getLast? = some b) (hp : project K b = project K a) (i : Fin 3) :
    ((edges (W.dropLast.map (project K))).map fun e => intCoord (stepDelta e.1 e.2) i).sum =
      intCoord b i - intCoord a i := by
  by_cases hlen : 1 < W.length
  · have hhP : (W.dropLast.map (project K)).head? = some (project K a) := by
      simp only [List.head?_map, List.head?_dropLast, ite_eq_left hlen, hh, Option.map_some]
    have he : W.dropLast ++ [b] = W := List.dropLast_append_getLast? b (by simp [hl])
    have hpW : W.dropLast.map (project K) ++ [project K a] = W.map (project K) := by
      rw [← hp, ← List.map_singleton, ← List.map_append, he]
    rw [cyclic_openSum (fun x y => intCoord (stepDelta x y) i) _ _ hhP, hpW, openSum_map]
    exact openSum_telescope _ (fun x => intCoord x i) W a b
      (hc.imp fun x y h => projected_step K hK x y h i) hh hl
  · obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hh
    cases T with
    | nil =>
      have hb : a = b := by simpa using hl
      subst b
      simp [edges]
    | cons y T => simp at hlen

end SFLean.Full.W.RTW043

module

public import SFLean.W.RTW073.Canonical
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW073

open SFLean.Full.Routes
open scoped Classical

def arcs {K : ℕ} (W : List (Cell K)) : List (Cell K × Cell K) := W.zip W.tail

theorem mem_repeats {K : ℕ} (W : List (Cell K)) (i j : ℕ) :
    (i,j) ∈ repeats W ↔ i < j ∧ j < W.length ∧ atCell W i = atCell W j := by
  simp only [repeats, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, l, ⟨hl, he⟩, hli, hkj⟩
    subst k
    subst l
    exact ⟨hl, hk, he⟩
  · rintro ⟨hij, hj, he⟩
    exact ⟨j, hj, i, ⟨hij, he⟩, rfl, rfl⟩

theorem repeats_sorted {K : ℕ} (W : List (Cell K)) :
    (repeats W).Pairwise (fun p q => p.2 ≤ q.2) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    simp
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_range]
    intro p hp q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
    exact hij.le

theorem first_repeat_properties {K : ℕ} (W : List (Cell K)) (i j : ℕ)
    (rest : List (ℕ × ℕ)) (h : repeats W = (i,j) :: rest) :
    i < j ∧ j < W.length ∧ atCell W i = atCell W j ∧ (W.take j).Nodup := by
  have hm : (i,j) ∈ repeats W := by rw [h]; simp
  obtain ⟨hij, hj, he⟩ := (mem_repeats W i j).mp hm
  refine ⟨hij, hj, he, ?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb hab heq
  have hb' : b < j := lt_of_lt_of_le hb (List.length_take_le _ _)
  have ha' : a < W.length := by have := List.length_take_le j W; omega
  have hbW : b < W.length := hb'.trans hj
  have heq' : atCell W a = atCell W b := by
    simpa [atCell, ha', hbW] using heq
  have hm' := (mem_repeats W a b).mpr ⟨hab, hbW, heq'⟩
  have hsort := repeats_sorted W
  rw [h, List.pairwise_cons] at hsort
  have hle : j ≤ b := by
    rcases List.mem_cons.mp (h ▸ hm') with heq | hmem
    · have := congrArg Prod.snd heq
      omega
    · exact hsort.1 (a,b) hmem
  omega

theorem repeats_nil_iff {K : ℕ} (W : List (Cell K)) : repeats W = [] ↔ W.Nodup := by
  constructor
  · intro h
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have he' : atCell W i = atCell W j := by simpa [atCell, hi, hj] using he
    have := (mem_repeats W i j).mpr ⟨hij, hj, he'⟩
    simp [h] at this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨i,j⟩ hm
    obtain ⟨hij, hj, he⟩ := (mem_repeats W i j).mp hm
    have hi := hij.trans hj
    have hget : W[i] = W[j] := by simpa [atCell, hi, hj] using he
    have := h.eq_of_getElem_eq hi hj hget
    omega

theorem arcs_split {K : ℕ} (A : List (Cell K)) (x : Cell K) (B : List (Cell K)) :
    arcs (A ++ x :: B) = arcs (A ++ [x]) ++ arcs (x :: B) := by
  induction A with
  | nil => simp [arcs]
  | cons a A ih =>
    cases A with
    | nil => simp [arcs]
    | cons b A => simpa [arcs] using congrArg (List.cons (a,b)) ih

theorem edges_cons_eq_arcs {K : ℕ} (x : Cell K) (M : List (Cell K)) :
    edges (x :: M) = arcs (x :: (M ++ [x])) := by
  have h := List.zip_append (l₁ := x :: M) (l₂ := M ++ [x])
    (r₁ := [x]) (r₂ := []) (by simp)
  simpa [edges, arcs] using h.symm

theorem arcs_remove {K : ℕ} (A M B : List (Cell K)) (x : Cell K) :
    (edges (x :: M) ++ arcs (A ++ x :: B)).Perm
      (arcs (A ++ x :: (M ++ x :: B))) := by
  rw [arcs_split A x B, arcs_split A x (M ++ x :: B)]
  have hs := arcs_split (x :: M) x B
  simp only [List.cons_append] at hs
  rw [hs, ← edges_cons_eq_arcs]
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := edges (x :: M)) (l₂ := arcs (A ++ [x]))).append_right
      (arcs (x :: B))

theorem repeat_split {K : ℕ} (W : List (Cell K)) (i j : ℕ)
    (rest : List (ℕ × ℕ)) (h : repeats W = (i,j) :: rest) :
    ∃ (A M B : List (Cell K)) (x : Cell K),
      W = A ++ x :: (M ++ x :: B) ∧ A.length = i ∧ j = i + M.length + 1 ∧
      (W.drop i).take (j-i) = x :: M ∧
      W.take (i+1) ++ W.drop (j+1) = A ++ x :: B ∧ (x :: M).Nodup := by
  obtain ⟨hij, hj, he, hn⟩ := first_repeat_properties W i j rest h
  have hi : i < W.length := hij.trans hj
  let A := W.take i
  let M := (W.drop (i+1)).take (j-(i+1))
  let B := W.drop (j+1)
  let x := atCell W i
  have hA : A.length = i := by simp [A, Nat.le_of_lt hi]
  have hM : M.length = j-(i+1) := by
    simp only [M, List.length_take, List.length_drop]
    omega
  have hjlen : j = i + M.length + 1 := by omega
  have htail : W.drop (i+1) = M ++ x :: B := by
    conv_lhs => rw [← List.take_append_drop (j-(i+1)) (W.drop (i+1))]
    change M ++ (W.drop (i+1)).drop (j-(i+1)) = M ++ x :: B
    rw [List.drop_drop, show i+1+(j-(i+1)) = j by omega,
      List.drop_eq_getElem_cons hj]
    congr 2
    simpa only [x, atCell, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some] using he.symm
  have hW : W = A ++ x :: (M ++ x :: B) := by
    conv_lhs => rw [← List.take_append_drop i W]
    rw [List.drop_eq_getElem_cons hi, htail]
    simp [A, x, atCell, hi]
  have hpref : W.take j = A ++ x :: M := by
    rw [hW, hjlen]
    have hlen : A.length + (x :: M).length = i + M.length + 1 := by simp [hA]; omega
    rw [← hlen]
    simpa only [List.append_assoc, List.cons_append, List.length_append] using
      (List.take_left (l₁ := A ++ x :: M) (l₂ := x :: B))
  refine ⟨A, M, B, x, hW, hA, hjlen, ?_, ?_, ?_⟩
  · rw [hW, ← hA, List.drop_left, hjlen, hA]
    have hsub : i + M.length + 1 - i = (x :: M).length := by simp; omega
    rw [hsub]
    simpa only [List.cons_append] using
      (List.take_left (l₁ := x :: M) (l₂ := x :: B))
  · have htake : W.take (i+1) = A ++ [x] := by
      rw [List.take_add_one]
      simp [A, x, atCell, hi]
    rw [htake]
    simp [B, List.append_assoc]
  · rw [hpref] at hn
    exact (List.nodup_append.mp hn).2.1

theorem arcs_eq_nil_of_nodup {K : ℕ} (W : List (Cell K)) (hn : W.Nodup)
    (he : W.head? = W.getLast?) : arcs W = [] := by
  by_cases hnil : W = []
  · simp [hnil, arcs]
  · have hh : W.head hnil = W.getLast hnil := by
      simpa only [List.head?_eq_some_head hnil, List.getLast?_eq_some_getLast hnil,
        Option.some.injEq] using he
    obtain ⟨x, rfl⟩ := (hn.head_eq_getLast_iff hnil).mp hh
    simp [arcs]

theorem arcs_eq_nil_of_length {K : ℕ} (W : List (Cell K)) (h : W.length ≤ 1) :
    arcs W = [] := by
  cases W with
  | nil => rfl
  | cons x W =>
    have hW : W = [] := by simpa using h
    simp [hW, arcs]

theorem cyclesAux_partition {K : ℕ} (n : ℕ) (W : List (Cell K))
    (he : W.head? = W.getLast?) (hl : W.length ≤ n+1) :
    ((cyclesAux n W).flatMap edges).Perm (arcs W) ∧
    ∀ c ∈ cyclesAux n W, c.Nodup ∧ cells c ⊆ cells W ∧ c ≠ [] := by
  induction n generalizing W with
  | zero =>
    simp only [cyclesAux, List.flatMap_nil, List.not_mem_nil, false_implies, forall_const,
      and_true]
    rw [arcs_eq_nil_of_length W hl]
  | succ n ih =>
    cases hr : repeats W with
    | nil =>
      simp only [cyclesAux, hr, List.flatMap_nil, List.not_mem_nil, false_implies,
        forall_const, and_true]
      rw [arcs_eq_nil_of_nodup W ((repeats_nil_iff W).mp hr) he]
    | cons p rest =>
      obtain ⟨i,j⟩ := p
      obtain ⟨A,M,B,x,hW,hA,hj,hc,hR,hn⟩ := repeat_split W i j rest hr
      have heR : (A ++ x :: B).head? = (A ++ x :: B).getLast? := by
        rw [hW] at he
        have hh : (A ++ x :: (M ++ x :: B)).head? = (A ++ x :: B).head? := by
          cases A <;> simp
        have ht : (A ++ x :: (M ++ x :: B)).getLast? =
            (A ++ x :: B).getLast? := by
          rw [show A ++ x :: (M ++ x :: B) = (A ++ x :: M) ++ x :: B by
            simp only [List.append_assoc, List.cons_append]]
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x B)]
        exact hh.symm.trans (he.trans ht)
      have hlR : (A ++ x :: B).length ≤ n+1 := by
        rw [hW] at hl
        simp only [List.length_append, List.length_cons] at hl ⊢
        omega
      obtain ⟨hpR, hcsR⟩ := ih (A ++ x :: B) heR hlR
      simp only [cyclesAux, hr, hc, hR, List.flatMap_cons]
      refine ⟨?_, ?_⟩
      · rw [hW]
        exact ((List.Perm.refl _).append hpR).trans (arcs_remove A M B x)
      · intro c hm
        rcases List.mem_cons.mp hm with hcx | hm
        · subst c
          refine ⟨hn, ?_, by simp⟩
          intro z hz
          change z ∈ W
          rw [hW]
          change z ∈ x :: M at hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · simp
          · simp [hz]
        · obtain ⟨hnc, hs, hne⟩ := hcsR c hm
          refine ⟨hnc, ?_, hne⟩
          intro z hz
          have hzR := hs hz
          change z ∈ A ++ x :: B at hzR
          change z ∈ W
          rw [hW]
          simpa only [List.mem_append, List.mem_cons] using
            (show z ∈ A ∨ z = x ∨ z ∈ M ∨ z = x ∨ z ∈ B from by
              simp only [List.mem_append, List.mem_cons] at hzR
              tauto)

theorem face_ne {K : ℕ} (x : Cell K) : ¬ face x x := by
  rintro ⟨i, hi, _⟩
  cases K <;> simp [coordDist] at hi

theorem closed_nonempty_length {K : ℕ} (c : List (Cell K)) (hc : closed c)
    (hne : c ≠ []) : 2 ≤ c.length := by
  cases c with
  | nil => contradiction
  | cons x c =>
    cases c with
    | nil =>
      have hh := hc 0 (by simp)
      simp only [List.length_singleton, Nat.zero_add, Nat.mod_one, atCell,
        List.getElem?_cons_zero, Option.getD_some] at hh
      exact (face_ne x hh).elim
    | cons y c => simp

theorem cycles_partition {K : ℕ} (P : List (Cell K)) (hP : closed P) :
    ((cycles P).flatMap edges).Perm (edges P) ∧
    (∀ c ∈ cycles P, closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧ cells c ⊆ cells P) ∧
    ((cycles P).map List.length).sum = P.length := by
  have hclose : (P ++ P.take 1).head? = (P ++ P.take 1).getLast? := by
    cases P with
    | nil => rfl
    | cons x P =>
      change some x = ((x :: P) ++ [x]).getLast?
      exact (List.getLast?_append_of_ne_nil (x :: P) (List.cons_ne_nil x [])).symm
  have hlen : (P ++ P.take 1).length ≤ P.length + 1 := by
    simp only [List.length_append, List.length_take]
    omega
  have ha : arcs (P ++ P.take 1) = edges P := by
    cases P with
    | nil => rfl
    | cons x P => simpa only [List.take_succ_cons, List.take_zero,
        List.cons_append] using (edges_cons_eq_arcs x P).symm
  obtain ⟨hp, hcs⟩ := cyclesAux_partition P.length (P ++ P.take 1) hclose hlen
  change ((cycles P).flatMap edges).Perm (arcs (P ++ P.take 1)) at hp
  rw [ha] at hp
  refine ⟨hp, ?_, ?_⟩
  · intro c hc
    obtain ⟨hn, hs, hne⟩ := hcs c hc
    have hcc : closed c := by
      rw [closed_iff_edges]
      intro e he
      have hm : e ∈ (cycles P).flatMap edges := List.mem_flatMap.mpr ⟨c,hc,he⟩
      exact (closed_iff_edges P).mp hP e (hp.mem_iff.mp hm)
    refine ⟨hcc, hn, closed_nonempty_length c hcc hne, ?_⟩
    intro x hx
    have hx' := hs hx
    change x ∈ P ++ P.take 1 at hx'
    change x ∈ P
    rcases List.mem_append.mp hx' with h | h
    · exact h
    · exact List.mem_of_mem_take h
  · simpa [List.length_flatMap, edges_length] using hp.length_eq

theorem CycleStepPartitionStatement_holds : CycleStepPartitionStatement := by
  intro K P _ hP
  exact cycles_partition P hP

end SFLean.Full.W.RTW073

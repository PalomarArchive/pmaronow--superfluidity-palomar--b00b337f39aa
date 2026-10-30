module

public import SFLean.W.RTW080.WalkLists
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

lemma mem_repeats {K : ℕ} (W : List (Cell K)) (i j : ℕ) :
    (i,j) ∈ repeats W ↔ i < j ∧ j < W.length ∧ atCell W i = atCell W j := by
  simp only [repeats, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', i', ⟨hi', heq⟩, hi, hj⟩
    subst i'
    subst j'
    exact ⟨hi', hj', heq⟩
  · rintro ⟨hij, hj, heq⟩
    exact ⟨j, hj, i, ⟨hij, heq⟩, rfl, rfl⟩

lemma repeats_ordered {K : ℕ} (W : List (Cell K)) :
    (repeats W).Pairwise (fun a b => a.2 ≤ b.2) := by
  unfold repeats
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j hj
    apply List.pairwise_map.mpr
    exact List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => le_refl j)
  · apply List.pairwise_lt_range.imp
    intro j k hjk a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i', _, rfl⟩ := List.mem_map.mp hb
    exact hjk.le

lemma repeat_head_properties {K : ℕ} (W : List (Cell K)) (i j : ℕ) (rest)
    (h : repeats W = (i,j) :: rest) :
    i < j ∧ j < W.length ∧ atCell W i = atCell W j ∧ (W.take j).Nodup := by
  have hm : (i,j) ∈ repeats W := by simp [h]
  obtain ⟨hij, hj, heq⟩ := (mem_repeats W i j).mp hm
  refine ⟨hij, hj, heq, ?_⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro a b ha hb hab he
  have hb' : b < j := by simpa [List.length_take, Nat.min_eq_left hj.le] using hb
  have ha' : a < W.length := by omega
  have hb'' : b < W.length := by omega
  have he' : atCell W a = atCell W b := by
    simpa [atCell_eq_getElem W a ha', atCell_eq_getElem W b hb''] using he
  have hm' := (mem_repeats W a b).mpr ⟨hab, hb'', he'⟩
  rw [h] at hm'
  have hord := repeats_ordered W
  rw [h, List.pairwise_cons] at hord
  rcases List.mem_cons.mp hm' with heq' | hm'
  · have : b = j := congrArg Prod.snd heq'
    omega
  · have := hord.1 (a,b) hm'
    omega

def pathEdges {α : Type*} : List α → List (α × α)
  | a :: b :: W => (a,b) :: pathEdges (b :: W)
  | _ => []

lemma pathEdges_split {α : Type*} (A : List α) (u : α) (B : List α) :
    pathEdges (A ++ u :: B) = pathEdges (A ++ [u]) ++ pathEdges (u :: B) := by
  induction A using List.twoStepInduction with
  | nil => simp [pathEdges]
  | singleton a => cases B <;> simp [pathEdges]
  | cons_cons a b A ih ih' => simpa [pathEdges] using congrArg (List.cons (a,b)) (ih' b)

lemma pathEdges_append_singleton {K : ℕ} (P : List (Cell K)) (a : Cell K) :
    pathEdges (P ++ [a]) = P.zip (P.drop 1 ++ [a]) := by
  induction P using List.twoStepInduction with
  | nil => rfl
  | singleton b => rfl
  | cons_cons b c P ih ih' => simpa [pathEdges] using congrArg (List.cons (b,c)) (ih' c)

lemma pathEdges_loop {K : ℕ} (a : Cell K) (P : List (Cell K)) :
    pathEdges (a :: P ++ [a]) = edges (a :: P) := by
  simpa [edges] using pathEdges_append_singleton (a :: P) a

lemma chain_iff_pathEdges {α : Type*} (R : α → α → Prop) (W : List α) :
    W.IsChain R ↔ ∀ e ∈ pathEdges W, R e.1 e.2 := by
  induction W using List.twoStepInduction with
  | nil => simp [pathEdges]
  | singleton a => simp [pathEdges]
  | cons_cons a b W ih ih' => simp only [pathEdges, List.isChain_cons_cons, List.forall_mem_cons, ih' b, Prod.forall]

lemma closed_iff_loop {K : ℕ} (a : Cell K) (P : List (Cell K)) :
    closed (a :: P) ↔ (a :: P ++ [a]).IsChain face := by
  rw [closed_iff_edges, chain_iff_pathEdges, pathEdges_loop]

lemma repeat_decomposition {K : ℕ} (W : List (Cell K)) (i j : ℕ)
    (hij : i < j) (hj : j < W.length) (he : atCell W i = atCell W j) :
    ∃ A M C : List (Cell K), ∃ u : Cell K,
      W = A ++ u :: M ++ u :: C ∧ A.length = i ∧ A.length + 1 + M.length = j ∧
      (W.drop i).take (j-i) = u :: M ∧
      W.take (i+1) ++ W.drop (j+1) = A ++ u :: C := by
  have hi : i < W.length := hij.trans hj
  let A := W.take i
  let T := W.drop (i+1)
  let u := atCell W i
  have hW : W = A ++ u :: T := by
    dsimp [A, T, u]
    rw [atCell_eq_getElem W i hi, List.getElem_cons_drop, List.take_append_drop]
  have hA : A.length = i := by simp [A, Nat.min_eq_left hi.le]
  have hjT : j-i-1 < T.length := by simp [T]; omega
  have heT : T[j-i-1] = u := by
    simp only [T, List.getElem_drop]
    have hind : i + 1 + (j-i-1) = j := by omega
    simpa only [hind] using (atCell_eq_getElem W j hj).symm.trans he.symm
  let M := T.take (j-i-1)
  let C := T.drop (j-i)
  have hT : T = M ++ u :: C := by
    dsimp [M, C]
    have hind : j-i = (j-i-1)+1 := by omega
    have heq : T.take (j-i-1) ++ T[j-i-1] :: T.drop ((j-i-1)+1) = T := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    simpa only [heT, ← hind] using heq.symm
  have hM : M.length = j-i-1 := by simp [M, Nat.min_eq_left hjT.le]
  refine ⟨A, M, C, u, ?_, hA, by omega, ?_, ?_⟩
  · simp only [hW, hT, List.append_assoc, List.cons_append]
  · rw [hW, hT, ← hA]
    simp only [List.drop_left]
    have hd : j - A.length = M.length+1 := by omega
    rw [hd]
    simp
  · rw [hW, hT, ← hA]
    have hj' : j+1 = A.length + (M.length+2) := by omega
    rw [hj']
    simp [List.take_append, List.drop_append, List.drop_cons, List.take_cons,
      Nat.add_sub_cancel_left, List.take_of_length_le (by omega : A.length ≤ A.length+1),
      List.drop_eq_nil_of_le (by omega : A.length ≤ A.length+(M.length+2)),
      List.drop_eq_nil_of_le (by omega : M.length ≤ M.length+1)]

lemma repeats_nil_nodup {K : ℕ} (W : List (Cell K)) (h : repeats W = []) : W.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  have hm := (mem_repeats W i j).mpr ⟨hij, hj, by
    simpa [atCell_eq_getElem W i hi, atCell_eq_getElem W j hj] using he⟩
  simpa [h] using hm

lemma loop_nodup_length {α : Type*} (W : List α) (hloop : W.head? = W.getLast?)
    (hnd : W.Nodup) : W.length ≤ 1 := by
  cases W with
  | nil => simp
  | cons a W =>
    cases W with
    | nil => simp
    | cons b W =>
      have he : (b :: W).getLast? = some a := by simpa using hloop.symm
      have ha : a ∈ b :: W := List.mem_of_getLast? he
      exact (List.nodup_cons.mp hnd).1 ha |>.elim

lemma pathEdges_eq_nil_of_short {α : Type*} (W : List α) (hlen : W.length ≤ 1) :
    pathEdges W = [] := by
  cases W with
  | nil => rfl
  | cons a W =>
    cases W with
    | nil => rfl
    | cons b W => simp at hlen

lemma pathEdges_dropLast {K : ℕ} (W : List (Cell K)) (hloop : W.head? = W.getLast?) :
    pathEdges W = edges W.dropLast := by
  cases W with
  | nil => rfl
  | cons a W =>
    cases W with
    | nil => rfl
    | cons b W =>
      have ha : a ∈ (a :: b :: W).getLast? := by rw [← hloop]; simp
      have he := List.dropLast_append_getLast? a ha
      rw [← he, pathEdges_append_singleton]
      simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]
      simp [edges]

lemma closed_dropLast_of_loop {K : ℕ} (W : List (Cell K))
    (hloop : W.head? = W.getLast?) (hchain : W.IsChain face) : closed W.dropLast := by
  rw [closed_iff_edges, ← pathEdges_dropLast W hloop]
  exact (chain_iff_pathEdges face W).mp hchain

lemma pathEdges_splice {K : ℕ} (A M C : List (Cell K)) (u : Cell K) :
    (edges (u :: M) ++ pathEdges (A ++ u :: C)).Perm
      (pathEdges (A ++ u :: (M ++ u :: C))) := by
  rw [pathEdges_split A u (M ++ u :: C),
    ← List.cons_append (a := u) (as := M) (bs := u :: C),
    pathEdges_split (u :: M) u C, pathEdges_loop, pathEdges_split A u C]
  simpa [List.append_assoc] using
    (List.perm_append_comm (l₁ := edges (u :: M)) (l₂ := pathEdges (A ++ [u]))).append_right
      (pathEdges (u :: C))

lemma repeat_split_facts {K : ℕ} (W : List (Cell K)) (i j : ℕ) (rest)
    (h : repeats W = (i,j) :: rest) (hchain : W.IsChain face)
    (hloop : W.head? = W.getLast?) :
    let c := (W.drop i).take (j-i)
    let V := W.take (i+1) ++ W.drop (j+1)
    closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧
      V.IsChain face ∧ V.head? = V.getLast? ∧ V.length < W.length ∧
      (∀ z ∈ c, z ∈ W) ∧ (∀ z ∈ V, z ∈ W) ∧
      (edges c ++ pathEdges V).Perm (pathEdges W) := by
  obtain ⟨hij, hj, he, hnd⟩ := repeat_head_properties W i j rest h
  obtain ⟨A, M, C, u, hW, hA, hj', hc, hV⟩ := repeat_decomposition W i j hij hj he
  change closed _ ∧ _
  rw [hc, hV]
  have hW' : W = A ++ u :: (M ++ u :: C) := by simpa [List.append_assoc] using hW
  have hch := (List.isChain_split.mp (hW' ▸ hchain)).2
  have hcm : (u :: M ++ [u]).IsChain face :=
    (List.isChain_split.mp hch).1
  have hcc : closed (u :: M) := (closed_iff_loop u M).mpr hcm
  have hnd' : (A ++ u :: M).Nodup := by
    have heq : W.take j = A ++ u :: M := by
      rw [hW', ← hj']
      simp [List.take_append, List.take_cons, List.take_of_length_le (by omega :
        A.length ≤ A.length+1+M.length), Nat.add_assoc, List.append_assoc]
    rwa [heq] at hnd
  have hvc : (A ++ u :: C).IsChain face := List.isChain_split.mpr
    ⟨(List.isChain_split.mp (hW' ▸ hchain)).1, (List.isChain_cons_split.mp hch).2⟩
  have hvl : (A ++ u :: C).head? = (A ++ u :: C).getLast? := by
    rw [hW'] at hloop
    have hh : (A ++ u :: (M ++ u :: C)).head? = (A ++ u :: C).head? := by
      cases A <;> rfl
    have ht : (A ++ u :: (M ++ u :: C)).getLast? = (A ++ u :: C).getLast? := by
      rw [List.getLast?_append_cons, List.getLast?_append_cons]
      simpa only [List.cons_append] using List.getLast?_append_cons (u :: M) u C
    rw [hh, ht] at hloop
    exact hloop
  have hcmnd : (u :: M).Nodup := (List.nodup_append.mp hnd').2.1
  have htwo : 2 ≤ (u :: M).length := by
    by_contra hlen
    have hnil : M = [] := by simpa using hlen
    subst M
    have hf := (closed_iff_edges [u]).mp hcc (u,u) (by simp [edges])
    obtain ⟨i, hi, _⟩ := hf
    cases K <;> simp_all [coordDist]
  refine ⟨hcc, hcmnd, htwo, hvc, hvl, ?_, ?_, ?_, ?_⟩
  · rw [hW']
    simp only [List.length_append, List.length_cons]
    omega
  · intro z hz
    rw [hW']
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  · intro z hz
    rw [hW']
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  · rw [hW']
    exact pathEdges_splice A M C u

end SFLean.Full.W.RTW080

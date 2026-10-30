module

public import SFLean.W.RTW074.ShellGeometry
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem openWalk_iff_chain {W : List Vertex} : openWalk W ↔ W.IsChain face := by
  constructor
  · intro h
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i < W.length := by omega
    simpa only [atCell, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some] using h i hi
  · intro h i hi
    have hi' : i < W.length := by omega
    simpa only [atCell, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some] using List.isChain_iff_getElem.mp h i hi

theorem pathIn_of_nnReach {S : Set Vertex} {a b : Vertex} (h : nnReach S a b) :
    ∃ W, pathIn S a b W := by
  obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h.2.2
  refine ⟨a :: l, openWalk_iff_chain.mpr (hc.imp fun _ _ hh => hh.2.2), rfl, ?_, ?_⟩
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl]
  · exact List.IsChain.induction (fun z => z ∈ S) (a :: l) hc
      (fun _ _ hh _ => hh.2.1) (fun _ => h.1)

theorem cellLT_irrefl {K : ℕ} (x : Cell K) : ¬ cellLT x x := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

theorem cellLT_trans {K : ℕ} {x y z : Cell K} (hxy : cellLT x y)
    (hyz : cellLT y z) : cellLT x z := by
  obtain ⟨i, hi, hxy⟩ := hxy
  obtain ⟨j, hj, hyz⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)), ?_⟩
    exact hxy.trans_eq (hj i hij)
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), hxy.trans hyz⟩
  · refine ⟨j, fun k hk => (hi k (hk.trans hji)).trans (hj k hk), ?_⟩
    exact (hi j hji).trans_lt hyz

theorem finite_relation_minimum {A : Type*} (r : A → A → Prop)
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (F : Finset A) (hF : F.Nonempty) : ∃ a ∈ F, ∀ b ∈ F, ¬ r b a := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.not_nonempty_empty] at hF
  | @insert a F ha ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hne
      by_cases hab : r a b
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro c hc hca
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hirr _ hca
        · exact hmin c hc (htrans hca hab)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro c hc hcb
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hab hcb
        · exact hmin c hc hcb
    · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst F
      exact ⟨a, by simp, by simpa using hirr a⟩

def fixedLists (F : Finset Vertex) : ℕ → Finset (List Vertex)
  | 0 => {[]}
  | n + 1 => F.biUnion fun x => (fixedLists F n).image (List.cons x)

theorem fixedLists_mem {F : Finset Vertex} {n : ℕ} {W : List Vertex} :
    W ∈ fixedLists F n ↔ W.length = n ∧ ∀ x ∈ W, x ∈ F := by
  induction n generalizing W with
  | zero => cases W <;> simp [fixedLists]
  | succ n ih =>
    cases W with
    | nil => simp [fixedLists]
    | cons x W => simp [fixedLists, ih, and_assoc, and_left_comm, and_comm]

theorem shortest_lex_path {S : Set Vertex} (hS : S.Finite) {a b : Vertex}
    (hex : ∃ W, pathIn S a b W) :
    ∃ W, pathIn S a b W ∧ ∀ W', pathIn S a b W' →
      W.length ≤ W'.length ∧ (W.length = W'.length → ¬ List.Lex cellLT W' W) := by
  have hn : ∃ n, ∃ W, pathIn S a b W ∧ W.length = n := by
    obtain ⟨W, hW⟩ := hex
    exact ⟨W.length, W, hW, rfl⟩
  let n := Nat.find hn
  let F := (fixedLists hS.toFinset n).filter (pathIn S a b)
  have hne : F.Nonempty := by
    obtain ⟨W, hp, hl⟩ := Nat.find_spec hn
    refine ⟨W, Finset.mem_filter.mpr ⟨fixedLists_mem.mpr ⟨hl, ?_⟩, hp⟩⟩
    intro z hz
    exact hS.mem_toFinset.mpr (hp.2.2.2 hz)
  obtain ⟨W, hW, hmin⟩ := finite_relation_minimum (List.Lex cellLT)
    (List.lex_irrefl cellLT_irrefl) (List.lex_trans cellLT_trans) F hne
  have hp : pathIn S a b W := (Finset.mem_filter.mp hW).2
  have hl : W.length = n := (fixedLists_mem.mp (Finset.mem_filter.mp hW).1).1
  refine ⟨W, hp, ?_⟩
  intro W' hp'
  refine ⟨hl ▸ Nat.find_min' hn ⟨W', hp', rfl⟩, ?_⟩
  intro heq
  apply hmin W'
  refine Finset.mem_filter.mpr ⟨fixedLists_mem.mpr ⟨heq ▸ hl, ?_⟩, hp'⟩
  intro z hz
  exact hS.mem_toFinset.mpr (hp'.2.2.2 hz)

theorem shellPath_valid {D : Set Vertex} (hD : D.Finite) (hc : connected 1 D)
    {a b : Vertex} (ha : a ∈ shell D) (hb : b ∈ shell D) :
    pathIn (shell D) a b (shellPath D a b) := by
  have hp := pathIn_of_nnReach (shell_connected hD hc ha hb)
  exact (Classical.epsilon_spec (shortest_lex_path (shell_finite hD) hp)).1

end SFLean.Full.W.RTW074

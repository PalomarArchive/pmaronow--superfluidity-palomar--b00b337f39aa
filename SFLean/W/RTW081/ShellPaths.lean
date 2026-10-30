module

public import SFLean.W.RTW081.ShellGeometry

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem openWalk_iff_chain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have hi' : i < W.length := by omega
    simpa only [atCell, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
      Option.getD_some] using h i hi
  · intro h i hi
    have hi' : i < W.length := by omega
    simpa only [atCell, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
      Option.getD_some] using h i hi

theorem nnReach_path {C : Set Vertex} {a b : Vertex} (h : nnReach C a b) :
    ∃ W, pathIn C a b W := by
  obtain ⟨L, hchain, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h.2.2
  refine ⟨a :: L, ?_, rfl, ?_, ?_⟩
  · exact (openWalk_iff_chain _).mpr (hchain.imp fun _ _ h => h.2.2)
  · simpa only [List.getLast?_eq_some_getLast (List.cons_ne_nil a L), hlast]
  · intro z hz
    exact hchain.induction (fun z => z ∈ C) _ (fun _ _ hab _ => hab.2.1)
      (fun _ => h.1) z hz

theorem finite_lists {A : Type*} {C : Set A} (hC : C.Finite) (n : ℕ) :
    {W : List A | W.length = n ∧ ∀ z ∈ W, z ∈ C}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List A)).subset
    intro W hW
    simpa using List.length_eq_zero_iff.mp hW.1
  | succ n ih =>
    apply ((hC.prod ih).image (fun p : A × List A => p.1 :: p.2)).subset
    rintro W ⟨hlen, hmem⟩
    cases W with
    | nil => simp at hlen
    | cons a L =>
      refine ⟨(a, L), ⟨hmem a (by simp), ?_, ?_⟩, rfl⟩
      · simpa only [List.length_cons, Nat.add_left_inj] using hlen
      · intro z hz
        exact hmem z (List.mem_cons_of_mem a hz)

theorem finite_minimal {A : Type*} (r : A → A → Prop)
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (s : Finset A) (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, ¬ r b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hse
      by_cases hab : r a b
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro c hc hca
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hirr _ hca
        · exact hmin c hc (htrans c a b hca hab)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hab
        · exact hmin c hc
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro b hb
      have hba : b = a := by simpa [he] using hb
      subst b
      exact hirr a

theorem cellLT_irrefl (a : Vertex) : ¬ cellLT a a := by
  rintro ⟨i, _, hi⟩
  exact (lt_irrefl _ hi)

theorem cellLT_trans {a b c : Vertex} (hab : cellLT a b) (hbc : cellLT b c) : cellLT a c := by
  obtain ⟨i, hie, hi⟩ := hab
  obtain ⟨j, hje, hj⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hie k hk).trans (hje k (hk.trans hij)), by rwa [← hje i hij]⟩
  · exact ⟨i, fun k hk => (hie k hk).trans (hje k hk), hi.trans hj⟩
  · exact ⟨j, fun k hk => (hie k (hk.trans hji)).trans (hje k hk), by rwa [hie j hji]⟩

theorem shellPath_spec {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {a b : Vertex} (ha : a ∈ shell C) (hb : b ∈ shell C) :
    pathIn (shell C) a b (shellPath C a b) := by
  have hex : ∃ W, pathIn (shell C) a b W := nnReach_path (shell_nnReach hC hc ha hb)
  have hn : ∃ n, ∃ W, pathIn (shell C) a b W ∧ W.length = n := by
    obtain ⟨W, hW⟩ := hex
    exact ⟨W.length, W, hW, rfl⟩
  let n := Nat.find hn
  obtain ⟨W, hW, hlen⟩ := Nat.find_spec hn
  let S : Set (List Vertex) := {W | pathIn (shell C) a b W ∧ W.length = n}
  have hs : S.Finite := (finite_lists (shell_finite hC) n).subset
    (fun W h => ⟨h.2, h.1.2.2.2⟩)
  obtain ⟨L, hL, hmin⟩ := finite_minimal (List.Lex cellLT)
    (List.lex_irrefl cellLT_irrefl)
    (fun _ _ _ h h' => List.lex_trans (fun h h' => cellLT_trans h h') h h')
    hs.toFinset ⟨W, hs.mem_toFinset.mpr ⟨hW, hlen⟩⟩
  have hL' : L ∈ S := hs.mem_toFinset.mp hL
  have hp : ∃ L, pathIn (shell C) a b L ∧
      ∀ W', pathIn (shell C) a b W' → L.length ≤ W'.length ∧
        (L.length = W'.length → ¬ List.Lex cellLT W' L) := by
    refine ⟨L, hL'.1, ?_⟩
    intro W' hW'
    have hbound : n ≤ W'.length := Nat.find_min' hn ⟨W', hW', rfl⟩
    refine ⟨hL'.2 ▸ hbound, ?_⟩
    intro heq
    exact hmin W' (hs.mem_toFinset.mpr ⟨hW', heq.symm.trans hL'.2⟩)
  exact (Classical.epsilon_spec hp).1

end SFLean.Full.W.RTW081

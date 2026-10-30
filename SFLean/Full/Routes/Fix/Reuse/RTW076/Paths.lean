module

-- Reused proof work from RTW076.
public import SFLean.Full.Routes.Fix.Reuse.RTW076.Geometry
public import Mathlib.Data.Set.Finite.List

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW076

lemma atCell_eq_getElem (W : List Vertex) {i : ℕ} (hi : i < W.length) :
    atCell W i = W[i] := by
  simp [atCell, hi]

lemma openWalk_iff_chain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    simpa only [atCell_eq_getElem W (i := i) (by omega), atCell_eq_getElem W hi] using h i hi
  · intro h i hi
    simpa only [atCell_eq_getElem W (i := i) (by omega), atCell_eq_getElem W hi] using h i hi

lemma path_exists {S : Set Vertex} {a b : Vertex} (h : nnReach S a b) :
    ∃ W, pathIn S a b W := by
  obtain ⟨W, hn, hc, ha, hb⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen h.2.2
  refine ⟨W, (openWalk_iff_chain W).mpr (hc.imp (fun _ _ he => he.2.2)), ?_, ?_, ?_⟩
  · simpa only [List.head?_eq_some_head hn] using congrArg some ha
  · simpa only [List.getLast?_eq_some_getLast hn] using congrArg some hb
  · exact List.IsChain.induction (fun x => x ∈ S) W hc (fun {_ _} he _ => he.2.1)
      (fun hW => by simpa only [ha] using h.1)

lemma cellLT_irrefl (x : Vertex) : ¬ cellLT x x := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

lemma cellLT_trans {x y z : Vertex} (hxy : cellLT x y) (hyz : cellLT y z) :
    cellLT x z := by
  obtain ⟨i, hi, hilt⟩ := hxy
  obtain ⟨j, hj, hjlt⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)),
      by rw [← hj i hij]; exact hilt⟩
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), hilt.trans hjlt⟩
  · exact ⟨j, fun k hk => (hi k (hk.trans hji)).trans (hj k hk),
      by rw [hi j hji]; exact hjlt⟩

lemma finite_supported_lists {S : Set Vertex} (hS : S.Finite) (n : ℕ) :
    {W : List Vertex | W.length = n ∧ cells W ⊆ S}.Finite := by
  have hf := (@List.finite_length_eq S hS n).image (List.map Subtype.val)
  apply hf.subset
  rintro W ⟨hlen, hmem⟩
  have hm : ∀ x ∈ W, x ∈ S := fun _ h => hmem h
  refine ⟨W.attachWith (fun x => x ∈ S) hm, ?_, ?_⟩
  · change (W.attachWith (fun x => x ∈ S) hm).length = n
    rw [List.length_attachWith]
    exact hlen
  · exact List.attachWith_map_subtype_val hm

lemma shellPath_spec {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {a b : Vertex} (ha : a ∈ shell C) (hb : b ∈ shell C) :
    pathIn (shell C) a b (shellPath C a b) := by
  obtain ⟨W, hW⟩ := path_exists ((shell_geometry hC hc).2 a ha b hb)
  let p : ℕ → Prop := fun n => ∃ W, pathIn (shell C) a b W ∧ W.length = n
  have hp : ∃ n, p n := ⟨W.length, W, hW, rfl⟩
  obtain ⟨U, hU, hlen⟩ := Nat.find_spec hp
  let S : Set (List Vertex) := {V | pathIn (shell C) a b V ∧ V.length = Nat.find hp}
  have hS : S.Finite := (finite_supported_lists (shell_geometry hC hc).1 _).subset
    (fun _ h => ⟨h.2, h.1.2.2.2⟩)
  have horder : IsStrictOrder (List Vertex) (List.Lex cellLT) :=
    { irrefl := List.lex_irrefl cellLT_irrefl
      trans := fun _ _ _ => List.lex_trans (fun h₁ h₂ => cellLT_trans h₁ h₂) }
  have hwf := @Set.Finite.wellFoundedOn _ (List.Lex cellLT) horder S hS
  obtain ⟨⟨V, hV⟩, _, hmin⟩ := hwf.has_min Set.univ ⟨⟨U, hU, hlen⟩, trivial⟩
  have hex : ∃ V, pathIn (shell C) a b V ∧
      ∀ V', pathIn (shell C) a b V' → V.length ≤ V'.length ∧
        (V.length = V'.length → ¬ List.Lex cellLT V' V) := by
    refine ⟨V, hV.1, fun V' hV' => ⟨?_, ?_⟩⟩
    · rw [hV.2]
      exact Nat.find_min' hp ⟨V', hV', rfl⟩
    · intro he
      exact hmin ⟨V', hV', he.symm.trans hV.2⟩ trivial
  exact (Classical.epsilon_spec hex).1

end SFLean.Full.Routes.Fix.Reuse.RTW076

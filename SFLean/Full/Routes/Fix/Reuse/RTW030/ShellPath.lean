module

-- Reused proof work from RTW030.
public import SFLean.Full.Routes.Fix.Reuse.RTW030.Transport
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.List.Lex
public import Mathlib.Order.PiLex

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes OAI.HardSphere

namespace SFLean.Full.Routes.Fix.Reuse.RTW030

theorem atCell_eq_getElem (W : List Vertex) (i : ℕ) (hi : i < W.length) :
    atCell W i = W[i] := by
  simp [atCell, List.getElem?_eq_getElem hi]

theorem openWalk_of_isChain (W : List Vertex) (h : W.IsChain face) : openWalk W := by
  intro i hi
  rw [atCell_eq_getElem W i (by omega), atCell_eq_getElem W (i + 1) hi]
  exact (List.isChain_iff_getElem.mp h) i hi

theorem bounded_shell_path (C : Finset Vertex) (hC : connected 1 (C : Set Vertex))
    (a : Vertex) (ha : a ∈ shell C) (b : Vertex) (hb : b ∈ shell C) :
    ∃ W, pathIn (shell C) a b W ∧ W.length ≤ 26 * C.card := by
  obtain ⟨p, hp, hs⟩ := Lattice.withinReach_simple_path
    ((shell_coord C a).mp ha) (shell_reach C hC a ha b hb)
  let W := p.support.map coordEquiv.symm
  have hchain : W.IsChain face := by
    apply List.isChain_map_of_isChain coordEquiv.symm _ p.isChain_adj_support
    intro x y hxy
    exact (face_coord _ _).mpr (by simpa [Lattice.nearestGraph] using hxy)
  have hmem : cells W ⊆ shell C := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    apply (shell_coord C _).mpr
    simpa using hs y hy
  have hn : W.Nodup := (List.nodup_map_iff coordEquiv.symm.injective).mpr hp.support_nodup
  have hlen : W.length ≤ (shell C).ncard := by
    calc
      W.length = W.toFinset.card := (List.toFinset_card_of_nodup hn).symm
      _ = (cells W).ncard := by
        rw [show cells W = (W.toFinset : Set Vertex) by ext x; simp [cells]]
        exact (Set.ncard_coe_finset _).symm
      _ ≤ (shell C).ncard := Set.ncard_le_ncard hmem (shell_finite C)
  refine ⟨W, ⟨openWalk_of_isChain W hchain, ?_, ?_, hmem⟩,
    hlen.trans (shell_card_le C)⟩
  · simp [W, List.head?_eq_some_head p.support_ne_nil]
  · simp [W, List.getLast?_eq_some_getLast p.support_ne_nil]

def pathCode (W : List Vertex) : List (Lex (Fin 3 → ℤ)) :=
  W.map fun x => toLex (intCoord x)

theorem pathCode_lt {W W' : List Vertex} (h : List.Lex cellLT W W') :
    pathCode W < pathCode W' := by
  induction h with
  | nil => exact List.Lex.nil
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons ih

theorem finite_lists_in (S : Set Vertex) (hS : S.Finite) (n : ℕ) :
    {W : List Vertex | W.length = n ∧ cells W ⊆ S}.Finite := by
  let : Finite S := hS
  have hf := (List.finite_length_eq S n).image (List.map (Subtype.val : S → Vertex))
  apply hf.subset
  intro W hW
  let V : List S := W.attach.map fun x => ⟨x.val, hW.2 x.property⟩
  refine ⟨V, ?_, ?_⟩
  · simpa [V] using hW.1
  · simp [V, List.map_map]

theorem shortest_lex_path (S : Set Vertex) (hS : S.Finite) (a b : Vertex)
    (hex : ∃ W, pathIn S a b W) :
    ∃ W, pathIn S a b W ∧
      ∀ W', pathIn S a b W' → W.length ≤ W'.length ∧
        (W.length = W'.length → ¬ List.Lex cellLT W' W) := by
  have hn : ∃ n, ∃ W, pathIn S a b W ∧ W.length = n := by
    obtain ⟨W, hW⟩ := hex
    exact ⟨W.length, W, hW, rfl⟩
  let n := Nat.find hn
  obtain ⟨W₀, hW₀, hlen₀⟩ := Nat.find_spec hn
  let T : Set (List Vertex) := {W | pathIn S a b W ∧ W.length = n}
  have hT : T.Finite := (finite_lists_in S hS n).subset (by
    intro W hW
    exact ⟨hW.2, hW.1.2.2.2⟩)
  obtain ⟨W, hW, hmin⟩ := Set.exists_min_image T pathCode hT ⟨W₀, hW₀, hlen₀⟩
  refine ⟨W, hW.1, ?_⟩
  intro W' hW'
  constructor
  · rw [hW.2]
    exact Nat.find_min' hn ⟨W', hW', rfl⟩
  · intro heq hlex
    have hW'T : W' ∈ T := ⟨hW', heq.symm.trans hW.2⟩
    exact not_lt_of_ge (hmin W' hW'T) (pathCode_lt hlex)

theorem ShellPathStatement_holds : SFLean.Full.Routes.ShellPathStatement := by
  intro C hC a ha b hb
  obtain ⟨W, hW, hbound⟩ := bounded_shell_path C hC a ha b hb
  have hex := shortest_lex_path (shell C) (shell_finite C) a b ⟨W, hW⟩
  have hsel := Classical.epsilon_spec hex
  change pathIn (shell C) a b (shellPath C a b) ∧
    (shellPath C a b).length ≤ 26 * C.card
  exact ⟨hsel.1, (hsel.2 W hW).1.trans hbound⟩

end SFLean.Full.Routes.Fix.Reuse.RTW030

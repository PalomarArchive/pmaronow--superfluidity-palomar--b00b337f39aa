module

public import SFLean.W.RTW071.Walks
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.Lex

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

def vertexKey (x : Vertex) : List ℤ := [intCoord x 0, intCoord x 1, intCoord x 2]

theorem cellLT_key {x y : Vertex} (h : cellLT x y) : vertexKey x < vertexKey y := by
  rcases h with ⟨i, hp, hi⟩
  fin_cases i
  · exact List.Lex.rel hi
  · have h0 := hp 0 (by decide)
    change intCoord x 0 = intCoord y 0 at h0
    change List.Lex (· < ·) [intCoord x 0, intCoord x 1, intCoord x 2]
      [intCoord y 0, intCoord y 1, intCoord y 2]
    rw [h0]
    exact .cons (.rel hi)
  · have h0 := hp 0 (by decide)
    have h1 := hp 1 (by decide)
    change intCoord x 0 = intCoord y 0 at h0
    change intCoord x 1 = intCoord y 1 at h1
    change List.Lex (· < ·) [intCoord x 0, intCoord x 1, intCoord x 2]
      [intCoord y 0, intCoord y 1, intCoord y 2]
    rw [h0, h1]
    exact .cons (.cons (.rel hi))

theorem listLex_key {W V : List Vertex} (h : List.Lex cellLT W V) :
    W.map vertexKey < V.map vertexKey := by
  induction h with
  | nil => exact List.Lex.nil
  | rel h => exact List.Lex.rel (cellLT_key h)
  | cons _ ih => exact List.Lex.cons ih

theorem finite_supported_lists {C : Set Vertex} (hC : C.Finite) (n : ℕ) :
    {W : List Vertex | W.length = n ∧ cells W ⊆ C}.Finite := by
  letI : Fintype C := hC.fintype
  apply ((List.finite_length_eq C n).image (List.map (fun x : C => x.1))).subset
  intro W hW
  let W' : List C := W.attach.map fun x => ⟨x.1, hW.2 x.2⟩
  refine ⟨W', ?_, ?_⟩
  · simpa [W'] using hW.1
  · simp [W', List.map_map, Function.comp_def]

theorem shellPath_in_shell {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {a b : Vertex} (ha : a ∈ shell C) (hb : b ∈ shell C) :
    pathIn (shell C) a b (shellPath C a b) := by
  obtain ⟨W, hW⟩ := pathIn_of_nnReach (shell_nnReach hC hc ha hb)
  have hex : ∃ n : ℕ, ∃ W : List Vertex, pathIn (shell C) a b W ∧ W.length = n :=
    ⟨W.length, W, hW, rfl⟩
  let n := Nat.find hex
  let S : Set (List Vertex) := {W | pathIn (shell C) a b W ∧ W.length = n}
  have hSfinite : S.Finite := by
    apply (finite_supported_lists (shell_finite hC) n).subset
    exact fun W hW => ⟨hW.2, hW.1.2.2.2⟩
  have hSne : S.Nonempty := by
    obtain ⟨V, hV, hlen⟩ := Nat.find_spec hex
    exact ⟨V, hV, hlen⟩
  obtain ⟨V, hV, hmin⟩ := Set.exists_min_image S (List.map vertexKey) hSfinite hSne
  have hbest : ∃ V : List Vertex, pathIn (shell C) a b V ∧
      ∀ V', pathIn (shell C) a b V' → V.length ≤ V'.length ∧
        (V.length = V'.length → ¬ List.Lex cellLT V' V) := by
    refine ⟨V, hV.1, ?_⟩
    intro V' hV'
    refine ⟨?_, ?_⟩
    · rw [hV.2]
      exact Nat.find_min' hex ⟨V', hV', rfl⟩
    · intro hlen hlex
      have hV'S : V' ∈ S := ⟨hV', hlen.symm.trans hV.2⟩
      exact not_lt_of_ge (hmin V' hV'S) (listLex_key hlex)
  exact (Classical.epsilon_spec hbest).1

end SFLean.Full.W.RTW071

module

public import SFLean.W.RTW071.ShellGeometry
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem atCell_eq_getElem {K : ℕ} (W : List (Cell K)) (i : ℕ) (hi : i < W.length) :
    atCell W i = W[i] := by simp [atCell, List.getElem?_eq_getElem hi]

theorem atCell_mem {K : ℕ} (W : List (Cell K)) (i : ℕ) (hi : i < W.length) :
    atCell W i ∈ W := by
  rw [atCell_eq_getElem W i hi]
  exact List.getElem_mem hi

theorem openWalk_iff_isChain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  simp only [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    simpa only [atCell_eq_getElem W i (by omega), atCell_eq_getElem W (i+1) hi] using h i hi
  · intro h i hi
    simpa only [atCell_eq_getElem W i (by omega), atCell_eq_getElem W (i+1) hi] using h i hi

theorem pathIn_of_nnReach {C : Set Vertex} {a b : Vertex} (h : nnReach C a b) :
    ∃ W, pathIn C a b W := by
  obtain ⟨l, hl, hb⟩ := List.exists_isChain_cons_of_relationReflTransGen h.2.2
  refine ⟨a :: l, (openWalk_iff_isChain _).mpr (hl.imp fun _ _ hab => hab.2.2), rfl, ?_, ?_⟩
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hb]
  · exact hl.induction (· ∈ C) _ (fun {_ _} hab _ => hab.2.1) (fun _ => h.1)

theorem openWalk_nnReach {W : List Vertex} (hw : openWalk W) {C : Set Vertex}
    {i j : ℕ} (hij : i ≤ j) (hj : j < W.length)
    (hC : ∀ k, i ≤ k → k ≤ j → atCell W k ∈ C) :
    nnReach C (atCell W i) (atCell W j) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact nnReach_refl (hC 0 (by omega) (by omega))
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact nnReach_refl (hC (j+1) (by omega) (by omega))
    · have hij' : i ≤ j := by omega
      have hr := ih hij' (by omega) (fun k hik hkj => hC k hik (by omega))
      exact ⟨hr.1, hC (j+1) (by omega) (by omega),
        hr.2.2.tail ⟨hr.2.1, hC (j+1) (by omega) (by omega), hw j hj⟩⟩

end SFLean.Full.W.RTW071

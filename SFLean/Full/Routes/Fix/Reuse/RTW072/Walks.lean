module

-- Reused proof work from RTW072.
public import SFLean.Full.Routes.Core
public import Mathlib.Data.List.Chain

@[expose] public section

namespace SFLean.Full.Routes.Fix.Reuse.RTW072

open SFLean.Full.Routes

theorem cell_ext {K : ℕ} {x y : Cell K} (h : ∀ i, x.coord i = y.coord i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

theorem atCell_eq_getElem {K : ℕ} (W : List (Cell K)) (i : ℕ) (hi : i < W.length) :
    atCell W i = W[i] := by
  simp [atCell, hi]

theorem openWalk_iff_chain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  simp only [openWalk, List.isChain_iff_getElem]
  constructor
  · intro h i hi
    simpa only [atCell_eq_getElem W i (by omega), atCell_eq_getElem W (i+1) hi] using h i hi
  · intro h i hi
    simpa only [atCell_eq_getElem W i (by omega), atCell_eq_getElem W (i+1) hi] using h i hi

end SFLean.Full.Routes.Fix.Reuse.RTW072

module

public import SFLean.W.RTW074.WalkFacts
public import SFLean.W.RTW074.IndexFacts

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem atCell_eq_getElem {W : List Vertex} {i : ℕ} (hi : i < W.length) :
    atCell W i = W[i] := by
  simp only [atCell, List.getElem?_eq_getElem hi, Option.getD_some]

theorem replace_openWalk {W U : List Vertex} {a b : Vertex} {i j : ℕ}
    (hW : openWalk W) (ha : W.head? = some a) (hb : W.getLast? = some b)
    (hi : i < W.length) (hj : j < W.length) (hU : openWalk U)
    (hUa : U.head? = some (atCell W i)) (hUb : U.getLast? = some (atCell W j)) :
    let V := W.take i ++ U ++ W.drop (j + 1)
    openWalk V ∧ V.head? = some a ∧ V.getLast? = some b := by
  have hc := openWalk_iff_chain.mp hW
  have hcU := openWalk_iff_chain.mp hU
  have hp : (W.take i ++ [atCell W i]).IsChain face := by
    rw [atCell_eq_getElem hi, ← List.take_succ_eq_append_getElem hi]
    exact hc.take _
  have hq : (atCell W j :: W.drop (j + 1)).IsChain face := by
    rw [atCell_eq_getElem hj, ← List.drop_eq_getElem_cons hj]
    exact hc.drop _
  have hUne : U ≠ [] := by intro he; simp only [he, List.head?_nil, reduceCtorEq] at hUa
  have hAU : (W.take i ++ U).IsChain face := by
    apply (hc.take i).append hcU
    intro x hx y hy
    have hy' : y = atCell W i := by
      symm
      simpa only [hUa, Option.mem_some_iff] using hy
    subst y
    exact (List.isChain_append.mp hp).2.2 x hx _ (by simp)
  dsimp only
  refine ⟨openWalk_iff_chain.mpr (hAU.append (hc.drop (j + 1)) ?_), ?_, ?_⟩
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hUne, hUb] at hx
    have hx' : x = atCell W j := by symm; simpa only [Option.mem_some_iff] using hx
    subst x
    exact hq.rel_head? hy
  · cases i with
    | zero =>
      simp [hUa, atCell_head ha]
    | succ i => simp [List.head?_append, List.head?_take, ha]
  · by_cases hj' : W.length ≤ j + 1
    · have he : j = W.length - 1 := by omega
      rw [List.drop_eq_nil_of_le hj', List.append_nil, List.getLast?_append_of_ne_nil _ hUne,
        hUb, he, atCell_last hb]
    · have hdrop : W.drop (j + 1) ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at hh
        omega
      rw [List.getLast?_append_of_ne_nil _ hdrop, List.getLast?_drop, if_neg hj', hb]

end SFLean.Full.W.RTW074

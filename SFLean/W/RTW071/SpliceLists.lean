module

public import SFLean.W.RTW071.Walks

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem replace_arc {W Q : List Vertex} {a b : Vertex} {i j : ℕ}
    (hw : openWalk W) (hhead : W.head? = some a) (hlast : W.getLast? = some b)
    (hij : i ≤ j) (hj : j < W.length)
    (hQ : openWalk Q) (hQhead : Q.head? = some (atCell W i))
    (hQlast : Q.getLast? = some (atCell W j)) :
    openWalk (W.take i ++ Q ++ W.drop (j+1)) ∧
      (W.take i ++ Q ++ W.drop (j+1)).head? = some a ∧
      (W.take i ++ Q ++ W.drop (j+1)).getLast? = some b := by
  have hi : i < W.length := by omega
  have hchain := (openWalk_iff_isChain W).mp hw
  have hbefore : (W.take i ++ [atCell W i]).IsChain face := by
    rw [atCell_eq_getElem W i hi, ← List.take_succ_eq_append_getElem hi]
    exact hchain.take _
  have hafter : ([atCell W j] ++ W.drop (j+1)).IsChain face := by
    rw [atCell_eq_getElem W j hj]
    simpa only [List.singleton_append, ← List.drop_eq_getElem_cons hj] using hchain.drop j
  have hb := (List.isChain_append.mp hbefore).2.2
  have ha := (List.isChain_append.mp hafter).2.2
  have hpq : (W.take i ++ Q).IsChain face := by
    apply (hchain.take i).append ((openWalk_iff_isChain Q).mp hQ)
    intro x hx y hy
    rw [hQhead] at hy
    have hy' : atCell W i = y := Option.mem_some_iff.mp hy
    subst y
    exact hb x hx _ (by simp)
  refine ⟨(openWalk_iff_isChain _).mpr (hpq.append (hchain.drop _) ?_), ?_, ?_⟩
  · intro x hx y hy
    have hQne : Q ≠ [] := by intro he; simp [he] at hQhead
    rw [List.getLast?_append_of_ne_nil _ hQne, hQlast] at hx
    have hx' : atCell W j = x := Option.mem_some_iff.mp hx
    subst x
    exact ha _ (by simp) y hy
  · by_cases hi0 : i = 0
    · subst i
      have he : atCell W 0 = a := by
        unfold atCell
        rw [← List.head?_eq_getElem?, hhead]
        rfl
      simp [List.head?_append, hQhead, he]
    · simp [List.head?_append, List.head?_take, hi0, hhead]
  · by_cases hdrop : W.drop (j+1) = []
    · have hjlast : j = W.length-1 := by
        have hd := List.length_eq_zero_iff.mpr hdrop
        simp only [List.length_drop] at hd
        omega
      rw [hdrop, List.append_nil, List.getLast?_append_of_ne_nil]
      · rw [hQlast, hjlast]
        simp only [atCell, ← List.getLast?_eq_getElem?, hlast, Option.getD_some]
      · intro he
        simp [he] at hQlast
    · rw [List.getLast?_append_of_ne_nil _ hdrop]
      have hd := congrArg List.getLast? (List.take_append_drop (j+1) W)
      rw [List.getLast?_append_of_ne_nil _ hdrop] at hd
      exact hd.trans hlast

end SFLean.Full.W.RTW071

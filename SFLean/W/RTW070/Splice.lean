module

public import SFLean.W.RTW070.Fuel
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW070
open SFLean.Full.Routes

theorem integer_dist_symm (x y : Vertex) :
    SFLean.Full.Routes.dist x y = SFLean.Full.Routes.dist y x := by
  unfold SFLean.Full.Routes.dist
  apply Finset.sup_congr rfl
  intro i _
  dsimp [coordDist]
  omega

theorem integer_dist_self (x : Vertex) : SFLean.Full.Routes.dist x x = 0 := by
  simp [SFLean.Full.Routes.dist, coordDist]

theorem shell_good : ShellGoodStatement := by
  rintro B C ⟨a, ha, rfl⟩ x ⟨hext, y, hy, hxy⟩ hx
  apply hext.1
  refine ⟨ha, hx, hy.2.2.tail ⟨hy.2.1, hx, ?_⟩⟩
  refine ⟨?_, ?_⟩
  · intro h
    subst y
    rw [integer_dist_self] at hxy
    omega
  · rw [integer_dist_symm]
    exact hxy.le

theorem openWalk_iff_isChain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    simpa only [atCell_eq_getElem W (i := i) (by omega), atCell_eq_getElem W hi] using h i hi
  · intro h i hi
    simpa only [atCell_eq_getElem W (i := i) (by omega), atCell_eq_getElem W hi] using h i hi

theorem replace_arc (W S : List Vertex) {p q : ℕ}
    (hW : openWalk W) (hp : p < W.length) (hq : q < W.length)
    (hS : openWalk S) (hhead : S.head? = some (atCell W p))
    (hlast : S.getLast? = some (atCell W q)) :
    openWalk (W.take p ++ S ++ W.drop (q+1)) ∧
    (W.take p ++ S ++ W.drop (q+1)).head? = W.head? ∧
    (W.take p ++ S ++ W.drop (q+1)).getLast? = W.getLast? := by
  have hc := (openWalk_iff_isChain W).mp hW
  have hs := (openWalk_iff_isChain S).mp hS
  have hpre := hc.take (p+1)
  rw [List.take_succ_eq_append_getElem hp] at hpre
  have hsuf := hc.drop q
  rw [List.drop_eq_getElem_cons hq] at hsuf
  have hl : (W.take p ++ S).IsChain face := (hc.take p).append hs (by
    intro x hx y hy
    rw [hhead] at hy
    have hy' : W[p] = y := by simpa [atCell_eq_getElem W hp] using hy
    subst y
    exact (List.isChain_append.mp hpre).2.2 x hx _ (by simp))
  refine ⟨(openWalk_iff_isChain _).mpr (hl.append (hc.drop (q+1)) ?_), ?_, ?_⟩
  · intro x hx y hy
    have hx' : W[q] = x := by simpa [hlast, atCell_eq_getElem W hq] using hx
    subst x
    exact (List.isChain_cons.mp hsuf).1 y hy
  · have he := congrArg List.head? (List.take_append_drop (p+1) W)
    rw [List.take_succ_eq_append_getElem hp] at he
    simpa only [List.head?_append, List.head?_cons, hhead, atCell_eq_getElem W hp,
      Option.or_assoc, Option.some_or] using he
  · have he := congrArg List.getLast? (List.take_append_drop (q+1) W)
    rw [List.take_succ_eq_append_getElem hq] at he
    simpa only [List.getLast?_append, List.getLast?_singleton, hlast,
      atCell_eq_getElem W hq, Option.some_or] using he

theorem getElem?_eq_some_atCell (W : List Vertex) {i : ℕ} (hi : i < W.length) :
    W[i]? = some (atCell W i) := by
  simp [atCell, List.getElem?_eq_getElem hi]

theorem splice_indices_interior {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks)
    (hhead : ∀ x ∈ W.head?, x ∉ B) (hlast : ∀ x ∈ W.getLast?, x ∉ B) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    0 < k ∧ j+1 < W.length := by
  have hk := first_bad h
  have hj := last_component_index h
  dsimp only
  constructor
  · by_contra hn
    have hk0 : k = 0 := by omega
    subst k
    apply hhead (atCell W 0) _ hk.2.1
    exact show W.head? = some (atCell W 0) from
      (List.head?_eq_getElem?).trans (getElem?_eq_some_atCell W hk.1)
  · by_contra hn
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    have hjB : atCell W j ∈ B := component_subset hj.2.2
    apply hlast (atCell W j) _ hjB
    have hji : W.length-1 = j := by dsimp only [j, C] at *; omega
    change W.getLast? = some (atCell W j)
    rw [List.getLast?_eq_getElem?, hji]
    exact getElem?_eq_some_atCell W hj.2.1

theorem spliceStep_bad_support {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks)
    (hgood :
      let C := component 1 B (atCell W k)
      let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
      cells (shellPath C (atCell W (k-1)) (atCell W (j+1))) ⊆ Bᶜ) :
    ∀ x ∈ spliceStep B W, x ∈ B → x ∈ W := by
  intro x hx hxB
  simp only [spliceStep, h, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact List.mem_of_mem_take hx
  · exact False.elim (hgood hx hxB)
  · exact List.mem_of_mem_drop hx

theorem spliceStep_correct {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} (h : badIndices B W = k :: ks) (hW : openWalk W)
    (hhead : ∀ x ∈ W.head?, x ∉ B) (hlast : ∀ x ∈ W.getLast?, x ∉ B)
    (hpath :
      let C := component 1 B (atCell W k)
      let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
      pathIn (shell C) (atCell W (k-1)) (atCell W (j+1))
        (shellPath C (atCell W (k-1)) (atCell W (j+1)))) :
    openWalk (spliceStep B W) ∧
    (spliceStep B W).head? = W.head? ∧ (spliceStep B W).getLast? = W.getLast? := by
  have hk := first_bad h
  have hj := splice_indices_interior h hhead hlast
  have hr := replace_arc W _ hW (p := k-1) (q :=
    ((List.range W.length).filter fun l =>
      atCell W l ∈ component 1 B (atCell W k)).getLast?.getD k + 1)
    (by omega) hj.2 hpath.1 hpath.2.1 hpath.2.2.1
  simpa only [spliceStep, h, Nat.add_assoc] using hr

theorem detour_correct_of_local_paths (B : Set Vertex) (W : List Vertex)
    (hW : openWalk W) (hhead : ∀ x ∈ W.head?, x ∉ B)
    (hlast : ∀ x ∈ W.getLast?, x ∉ B)
    (hpaths : ∀ V : List Vertex, openWalk V → V.head? = W.head? →
      V.getLast? = W.getLast? → (∀ x ∈ V, x ∈ B → x ∈ W) →
      ∀ k ks, badIndices B V = k :: ks →
      let C := component 1 B (atCell V k)
      let j := ((List.range V.length).filter fun l => atCell V l ∈ C).getLast?.getD k
      pathIn (shell C) (atCell V (k-1)) (atCell V (j+1))
        (shellPath C (atCell V (k-1)) (atCell V (j+1)))) :
    openWalk (detour B W) ∧ (detour B W).head? = W.head? ∧
      (detour B W).getLast? = W.getLast? ∧ cells (detour B W) ⊆ Bᶜ := by
  let I := fun V : List Vertex => openWalk V ∧ V.head? = W.head? ∧
    V.getLast? = W.getLast? ∧ ∀ x ∈ V, x ∈ B → x ∈ W
  have hI : I W := ⟨hW, rfl, rfl, fun _ hx _ => hx⟩
  have hs : ∀ V, I V → ∀ k ks, badIndices B V = k :: ks →
      let C := component 1 B (atCell V k)
      let j := ((List.range V.length).filter fun l => atCell V l ∈ C).getLast?.getD k
      pathIn (shell C) (atCell V (k-1)) (atCell V (j+1))
        (shellPath C (atCell V (k-1)) (atCell V (j+1))) := by
    intro V hV
    exact hpaths V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
  have hg : ∀ V, I V → ∀ k ks, badIndices B V = k :: ks →
      let C := component 1 B (atCell V k)
      let j := ((List.range V.length).filter fun l => atCell V l ∈ C).getLast?.getD k
      cells (shellPath C (atCell V (k-1)) (atCell V (j+1))) ⊆ Bᶜ := by
    intro V hV k ks hbad
    exact Set.Subset.trans (hs V hV k ks hbad).2.2.2
      (shell_good B _ ⟨atCell V k, (first_bad hbad).2.1, rfl⟩)
  have hstep : ∀ V, I V → I (spliceStep B V) := by
    intro V hV
    cases hbad : badIndices B V with
    | nil => simpa only [spliceStep, hbad] using hV
    | cons k ks =>
      have hh : ∀ x ∈ V.head?, x ∉ B := by simpa only [hV.2.1] using hhead
      have ht : ∀ x ∈ V.getLast?, x ∉ B := by simpa only [hV.2.2.1] using hlast
      obtain ⟨hc, hh', ht'⟩ := spliceStep_correct hbad hV.1 hh ht (hs V hV k ks hbad)
      refine ⟨hc, hh'.trans hV.2.1, ht'.trans hV.2.2.1, ?_⟩
      intro x hx hxB
      exact hV.2.2.2 x (spliceStep_bad_support hbad (hg V hV k ks hbad) x hx hxB) hxB
  obtain ⟨hres, hgood⟩ := detour_good_of_invariant B W I hI hstep hg
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hgood⟩

end SFLean.Full.W.RTW070

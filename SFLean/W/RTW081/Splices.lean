module

public import SFLean.W.RTW081.WalkGeometry

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem head_drop {W : List Vertex} {l : ℕ} (hl : l < W.length) :
    (W.drop l).head? = some (atCell W l) := by
  simp [List.head?_eq_getElem?, List.getElem?_drop, atCell_eq hl, hl]

theorem last_take {W : List Vertex} {u : ℕ} (hu : u < W.length) :
    (W.take (u+1)).getLast? = some (atCell W u) := by
  simp [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega : u+1 ≤ W.length),
    List.getElem?_take, atCell_eq hu, hu]

theorem atCell_head {W : List Vertex} {a : Vertex} (ha : W.head? = some a) :
    atCell W 0 = a := by
  simp only [atCell, ← List.head?_eq_getElem?, ha, Option.getD_some]

theorem atCell_last {W : List Vertex} {b : Vertex} (hb : W.getLast? = some b) :
    atCell W (W.length-1) = b := by
  simp only [atCell, ← List.getLast?_eq_getElem?, hb, Option.getD_some]

theorem replace_walk {W R : List Vertex} {l u : ℕ}
    (hW : W.IsChain face) (hlu : l ≤ u) (hu : u < W.length)
    (hR : R.IsChain face) (hh : R.head? = some (atCell W l))
    (ht : R.getLast? = some (atCell W u)) :
    (W.take l ++ R ++ W.drop (u+1)).IsChain face ∧
    (W.take l ++ R ++ W.drop (u+1)).head? = W.head? ∧
    (W.take l ++ R ++ W.drop (u+1)).getLast? = W.getLast? := by
  have hl : l < W.length := hlu.trans_lt hu
  have hp := List.isChain_append.mp (show (W.take l ++ W.drop l).IsChain face by
    simpa only [List.take_append_drop] using hW)
  have hs := List.isChain_append.mp (show (W.take (u+1) ++ W.drop (u+1)).IsChain face by
    simpa only [List.take_append_drop] using hW)
  have hc : (W.take l ++ R).IsChain face := hp.1.append hR (by
    intro x hx y hy
    rw [hh] at hy
    have he : atCell W l = y := Option.mem_some_iff.mp hy
    subst y
    exact hp.2.2 x hx _ (by rw [head_drop hl]; simp))
  refine ⟨hc.append hs.2.1 ?_, ?_, ?_⟩
  · intro x hx y hy
    have hne : R ≠ [] := by intro he; simp [he] at hh
    have he : x = atCell W u := by
      exact (Option.mem_some_iff.mp (show x ∈ some (atCell W u) from by
        simpa only [List.getLast?_append, ht, Option.some_or] using hx)).symm
    subst x
    exact hs.2.2 _ (by rw [last_take hu]; simp) y hy
  · have hne : R ≠ [] := by intro he; simp [he] at hh
    by_cases hl0 : l = 0
    · subst l
      simp only [List.take_zero, List.nil_append, List.head?_append, hh, Option.some_or]
      simpa only [List.drop_zero] using (head_drop (W := W) (l := 0) (by omega)).symm
    · have hhleft : (W.take l).head? = W.head? := by simp [List.head?_take, hl0]
      have hhleftne : (W.take l).head? ≠ none := by
        rw [hhleft]
        intro h; have := List.head?_eq_none_iff.mp h; subst W; simp at hu
      simp only [List.head?_append, hhleft]
      cases he : W.head? <;> simp_all
  · by_cases htail : u+1 = W.length
    · rw [htail, List.drop_length, List.append_nil, List.getLast?_append, ht]
      simp only [Option.some_or]
      simpa only [htail, List.take_length] using (last_take hu).symm
    · have hd : (W.drop (u+1)).getLast? = W.getLast? := by
        rw [List.getLast?_drop, if_neg (by omega)]
      have htne : W.getLast? ≠ none := by
        intro h; have := List.getLast?_eq_none_iff.mp h; subst W; simp at hu
      simp only [List.getLast?_append, hd]
      cases he : W.getLast? <;> simp_all

def walkData (B : Set Vertex) (P : List Vertex) (a b : Vertex) (W : List Vertex) : Prop :=
  W.IsChain face ∧ W.head? = some a ∧ W.getLast? = some b ∧
    ∀ z ∈ W, supported B P z

theorem splice_data {B : Set Vertex} {P W : List Vertex} {a b : Vertex}
    (hfinite : ∀ C ∈ metComponents B P, C.Finite)
    (hext : ∀ C ∈ metComponents B P, a ∈ exterior C ∧ b ∈ exterior C)
    (hW : walkData B P a b W) : walkData B P a b (spliceStep B W) := by
  rcases hbad : badIndices B W with _ | ⟨k, ks⟩
  · simpa only [spliceStep, hbad] using hW
  · obtain ⟨hk, hkB, hfirst⟩ := bad_first hbad
    let C := component 1 B (atCell W k)
    have hkC : atCell W k ∈ C := reaches_refl hkB
    have hkP := supported_bad (hW.2.2.2 _ (atCell_mem hk)) hkB
    have hmet : C ∈ metComponents B P := mem_metComponents.mpr ⟨_, hkP, hkB, rfl⟩
    have hsub : C ⊆ B := component_subset
    have haC := (hext C hmet).1
    have hbC := (hext C hmet).2
    obtain ⟨hkj, hj, hjC, hlast⟩ := last_visit hk hkC
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    change k ≤ j at hkj
    change j < W.length at hj
    change atCell W j ∈ C at hjC
    change ∀ i, j < i → i < W.length → atCell W i ∉ C at hlast
    have hk0 : 0 < k := by
      by_contra hn
      have he : k = 0 := by omega
      have : a ∈ C := by simpa only [he, atCell_head hW.2.1] using hkC
      exact haC.1 this
    have hj1 : j+1 < W.length := by
      by_contra hn
      have he : j = W.length-1 := by omega
      have : b ∈ C := by simpa only [he, atCell_last hW.2.2.1] using hjC
      exact hbC.1 this
    have hkprev : k-1 < W.length := by omega
    have hface₁ : face (atCell W (k-1)) (atCell W k) := by
      have h := (openWalk_iff_chain W).mpr hW.1 (k-1) (by omega)
      simpa only [Nat.sub_add_cancel hk0] using h
    have hface₂ : face (atCell W (j+1)) (atCell W j) :=
      face_symm ((openWalk_iff_chain W).mpr hW.1 j hj1)
    have haS : atCell W (k-1) ∈ shell C := by
      refine ⟨prefix_exterior hW.1 hW.2.1 haC hkprev ?_, _, hkC, face_dist hface₁⟩
      intro l hl hC
      exact hfirst l (by omega) (hsub hC)
    have hbS : atCell W (j+1) ∈ shell C :=
      ⟨suffix_exterior hW.1 hW.2.2.1 hbC hj1 (fun l hl hlW => hlast l (by omega) hlW),
        _, hjC, face_dist hface₂⟩
    have hpath := shellPath_spec (hfinite C hmet) (component_connected hkB) haS hbS
    have hreplace := replace_walk hW.1 (by omega : k-1 ≤ j+1) hj1
      ((openWalk_iff_chain _).mp hpath.1) hpath.2.1 hpath.2.2.1
    rw [spliceStep, hbad]
    change walkData B P a b
      (W.take (k-1) ++ shellPath C (atCell W (k-1)) (atCell W (j+1)) ++ W.drop (j+2))
    refine ⟨hreplace.1, hreplace.2.1.trans hW.2.1, hreplace.2.2.trans hW.2.2.1, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact hW.2.2.2 z (List.mem_of_mem_take hz)
      · exact Or.inr ⟨C, hmet, hpath.2.2.2 hz⟩
    · exact hW.2.2.2 z (List.mem_of_mem_drop hz)

theorem splice_eq_of_supported {B B' : Set Vertex} {P W : List Vertex}
    (heq : metComponents B P = metComponents B' P)
    (hW : ∀ z ∈ W, supported B P z) : spliceStep B W = spliceStep B' W := by
  have hbad : badIndices B W = badIndices B' W := by
    apply List.filter_congr
    intro i hi
    simp only [List.mem_range] at hi
    simp only [supported_bad_iff heq (hW _ (atCell_mem hi))]
  unfold spliceStep
  rw [hbad]
  split
  · rfl
  · rename_i k ks he
    obtain ⟨hk, hkB', _⟩ := bad_first he
    have hkB := (supported_bad_iff heq (hW _ (atCell_mem hk))).mpr hkB'
    have hkP := supported_bad (hW _ (atCell_mem hk)) hkB
    rw [original_component_eq heq hkP hkB]

theorem detour_local {B B' : Set Vertex} {P W : List Vertex} {a b : Vertex}
    (heq : metComponents B P = metComponents B' P)
    (hfinite : ∀ C ∈ metComponents B P, C.Finite)
    (hext : ∀ C ∈ metComponents B P, a ∈ exterior C ∧ b ∈ exterior C)
    (hW : walkData B P a b W) :
    detour B W = detour B' W ∧ ∀ z ∈ detour B W, supported B P z := by
  have hinv : ∀ n, walkData B P a b ((spliceStep B)^[n] W) ∧
      (spliceStep B)^[n] W = (spliceStep B')^[n] W := by
    intro n
    induction n with
    | zero => exact ⟨hW, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨splice_data hfinite hext ih.1,
        (splice_eq_of_supported heq ih.1.2.2.2).trans (congrArg (spliceStep B') ih.2)⟩
  exact ⟨(hinv W.length).2, (hinv W.length).1.2.2.2⟩

end SFLean.Full.W.RTW081

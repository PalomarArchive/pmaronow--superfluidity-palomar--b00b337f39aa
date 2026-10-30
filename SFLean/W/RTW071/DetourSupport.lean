module

public import SFLean.W.RTW071.SpliceGeometry

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem iterate_detour_support {B : Set Vertex} {W : List Vertex} {a b : Vertex}
    (hw : openWalk W) (hhead : W.head? = some a) (hlast : W.getLast? = some b)
    (Cs : Set (Set Vertex))
    (hCs : ∀ C ∈ Cs, isComponent 1 B C ∧ C.Finite ∧ a ∈ exterior C ∧ b ∈ exterior C)
    (hbad : ∀ x ∈ W, x ∈ B → component 1 B x ∈ Cs) (n : ℕ) :
    openWalk ((spliceStep B)^[n] W) ∧ ((spliceStep B)^[n] W).head? = some a ∧
      ((spliceStep B)^[n] W).getLast? = some b ∧
      ∀ z ∈ (spliceStep B)^[n] W, z ∈ W ∨ ∃ C ∈ Cs, z ∈ shell C := by
  induction n with
  | zero => exact ⟨hw, hhead, hlast, fun z hz => Or.inl hz⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize hV : (spliceStep B)^[n] W = V at ih ⊢
    cases hbadi : badIndices B V with
    | nil => simpa only [spliceStep, hbadi] using ih
    | cons k ks =>
      have hk := badIndices_first hbadi
      have hxV := atCell_mem V k hk.1
      have hxW : atCell V k ∈ W := by
        rcases ih.2.2.2 _ hxV with hx | ⟨C, hC, hx⟩
        · exact hx
        · exact False.elim (shell_good (hCs C hC).1 hx hk.2.1)
      have hC := hCs _ (hbad _ hxW hk.2.1)
      have hs := spliceStep_spec ih.1 ih.2.1 ih.2.2.1 hbadi hC.2.1 hC.2.2.1 hC.2.2.2
      refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
      intro z hz
      rcases hs.2.2.2 z hz with hz | hz
      · exact ih.2.2.2 z hz
      · exact Or.inr ⟨_, hbad _ hxW hk.2.1, hz⟩

theorem project_arc_mem {K : ℕ} {W : List Vertex} {a b : Vertex}
    (hhead : W.head? = some a) (hlast : W.getLast? = some b) (hne : a ≠ b)
    (hproj : project K a = project K b) :
    ∀ z ∈ W, project K z ∈ W.dropLast.map (project K) := by
  have hlen : 1 < W.length := by
    cases W with
    | nil => simp at hhead
    | cons x t =>
      cases t with
      | nil => simp only [List.head?_cons, Option.some.injEq] at hhead
               simp only [List.getLast?_singleton, Option.some.injEq] at hlast
               exact (hne (hhead.symm.trans hlast)).elim
      | cons y t => simp only [List.length_cons]; omega
  have ha : a ∈ W.dropLast := by
    have h := List.head?_dropLast (xs := W)
    rw [if_pos hlen, hhead] at h
    exact List.mem_of_mem_head? (h ▸ (by simp : a ∈ (some a : Option Vertex)))
  obtain ⟨P, hP⟩ := List.getLast?_eq_some_iff.mp hlast
  intro z hz
  rw [hP] at hz
  rcases List.mem_append.mp hz with hz | hz
  · apply List.mem_map.mpr
    refine ⟨z, ?_, rfl⟩
    simpa only [hP, List.dropLast_concat] using hz
  · have he : z = b := List.mem_singleton.mp hz
    subst z
    exact List.mem_map.mpr ⟨a, ha, hproj⟩

end SFLean.Full.W.RTW071

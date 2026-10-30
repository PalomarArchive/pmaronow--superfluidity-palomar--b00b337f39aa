module

public import SFLean.Full.Torus.DilationNodes
public import Mathlib.GroupTheory.Perm.List

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LTX002

open SFLean.Full.Torus SFLean.Full.Defs.Paths
open scoped Classical

theorem listChoice_eligible (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) (i : Row p)
    (hi : i ∈ L.entries) : eligible p s i := by
  unfold listChoices at hL
  split_ifs at hL with _h
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    have hi' : i ∈ l := List.mem_of_mem_take (by simpa [← he] using hi)
    have him : i ∈ eligibleRows p s v := by
      simpa using (List.perm_of_mem_permutations hl).mem_iff.mp hi'
    exact (Finset.mem_filter.mp him).2.2
  · have he : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    simp [he] at hi

theorem selected_retained_eligible (p : SlabParams) (z : Marked p)
    (hz : selected p z) (i : Row p) (hi : i ∈ retained p z.2) :
    eligible p z.1 i := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hi
  exact listChoice_eligible p z.1 v (z.2 v) (hz.2 v) i (List.mem_toFinset.mp hv)

theorem assigned_mem_slots (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∈ retained p z.2) : z.1.2.1.val i ∈ slots p (expose p z) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro k ω hk
  by_cases hkr : k ∈ retained p z.2
  · simp [expose, hkr] at hk
  · simp only [expose, ite_eq_right hkr, Sum.inr.injEq, Prod.mk.injEq] at hk
    exact hkr (z.1.2.1.property.1 hk.1 ▸ hi)

theorem selected_path_permitted (p : SlabParams) (z : Marked p)
    (hz : selected p z) (i : Row p) (hi : i ∈ retained p z.2) :
    pathOf p z.1 i ∈ permitted p (expose p z) i (z.1.2.1.val i) := by
  have he := selected_retained_eligible p z hz i hi
  refine ⟨he.2.2.1, he.2.2.2, ?_⟩
  intro k j η hk t
  by_cases hkr : k ∈ retained p z.2
  · simp [expose, hkr] at hk
  · simp only [expose, ite_eq_right hkr, Sum.inr.injEq, Prod.mk.injEq] at hk
    have hik : i ≠ k := by intro h; exact hkr (h ▸ hi)
    simpa [← hk.2, pathOf, particlePath] using hz.1.1 t i k hik

end SFLean.Full.W.LTX002

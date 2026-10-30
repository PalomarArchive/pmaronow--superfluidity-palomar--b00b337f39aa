module

public import SFLean.W.LTX034.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX034

open SFLean.Full.Defs.Paths SFLean.Full.Torus

def pairLists (p : SlabParams) (a b : Row p) (v w : Cell p) : Allocation p :=
  fun u => if u = v then ⟨if v = w then [a, b] else [a]⟩
    else if u = w then ⟨[b]⟩ else ⟨[]⟩

def pairExposed (p : SlabParams) (a b : Row p) (v w : Cell p)
    (Y Z : Configuration p.N (side p)) (ζ : RowPath p) : Exposed p :=
  ((Y, Z), (fun _ => false, (pairLists p a b v w,
    fun i => if i = a ∨ i = b then Sum.inl () else Sum.inr (i, ζ))))

theorem pairLists_mem (p : SlabParams) (a b i : Row p) (v w u : Cell p) :
    i ∈ (pairLists p a b v w u).entries ↔
      (u = v ∧ i = a) ∨ (u = w ∧ i = b) := by
  by_cases hvw : v = w <;> by_cases hu : u = v <;> by_cases huw : u = w <;>
    simp_all [pairLists]

theorem pair_rows (p : SlabParams) (a b : Row p) (v w : Cell p)
    (Y Z : Configuration p.N (side p)) (ζ : RowPath p) :
    rows p (pairExposed p a b v w Y Z ζ) = {a, b} := by
  ext i
  simp [rows, retained, pairExposed, pairLists_mem, exists_or]

theorem pair_slots (p : SlabParams) (a b : Row p) (v w : Cell p)
    (Y Z : Configuration p.N (side p)) (ζ : RowPath p) :
    slots p (pairExposed p a b v w Y Z ζ) = {a, b} := by
  ext i
  simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hi
    exact h i ζ (by simp [pairExposed, hi])
  · intro hi k η hk
    change (if k = a ∨ k = b then Sum.inl () else Sum.inr (k, ζ)) =
      Sum.inr (i, η) at hk
    by_cases h : k = a ∨ k = b
    · rw [if_pos h] at hk
      cases hk
    · rw [if_neg h] at hk
      have hki : k = i := (Prod.mk.inj (Sum.inr.inj hk)).1
      exact h (hki.symm ▸ hi)

theorem pair_valid (p : SlabParams) (a b : Row p) (hab : a ≠ b)
    (v w : Cell p) (Y Z : Configuration p.N (side p)) (ζ : RowPath p)
    (ha : inCell p v (Y a)) (hb : inCell p w (Y b))
    (hsize : p.m * p.M = if v = w then 2 else 1) :
    ValidTables p (pairExposed p a b v w Y Z ζ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    change (pairLists p a b v w u).entries.Nodup ∧
      ((pairLists p a b v w u).entries.length = p.m * p.M ∨
        (pairLists p a b v w u).entries = [])
    rw [hsize]
    by_cases hvw : v = w <;> by_cases hu : u = v <;> by_cases huw : u = w <;>
      simp_all [pairLists]
  · intro u u' hne
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    have hi0 := (pairLists_mem p a b i v w u).mp (List.mem_toFinset.mp hi)
    have hi1 := (pairLists_mem p a b i v w u').mp (List.mem_toFinset.mp hi')
    rcases hi0 with ⟨hu, hi⟩ | ⟨hu, hi⟩ <;>
      rcases hi1 with ⟨hu', hi'⟩ | ⟨hu', hi'⟩ <;> simp_all
  · intro i hi
    change inCell p (anchor p (pairExposed p a b v w Y Z ζ) i) (Y i)
    unfold anchor
    split_ifs with hex
    · have hmem := (pairLists_mem p a b i v w hex.choose).mp hex.choose_spec
      rcases hmem with ⟨hu, hi⟩ | ⟨hu, hi⟩
      · rw [hu, hi]
        exact ha
      · rw [hu, hi]
        exact hb
    · have hi' : i = a ∨ i = b := by
        have hh : i ∈ rows p (pairExposed p a b v w Y Z ζ) := hi
        simpa only [pair_rows, Finset.mem_insert, Finset.mem_singleton] using hh
      apply False.elim
      apply hex
      rcases hi' with hia | hib
      · exact ⟨v, (pairLists_mem p a b i v w v).mpr (Or.inl ⟨rfl, hia⟩)⟩
      · exact ⟨w, (pairLists_mem p a b i v w w).mpr (Or.inr ⟨rfl, hib⟩)⟩

theorem pair_avoids (p : SlabParams) (a b : Row p) (v w : Cell p)
    (Y Z : Configuration p.N (side p)) (η ζ : RowPath p)
    (h : ∀ s, r p < torusDistance (side p) (η s) (ζ s)) :
    avoidsFrozen p (pairExposed p a b v w Y Z ζ) η := by
  intro k j ω hk s
  change (if k = a ∨ k = b then Sum.inl () else Sum.inr (k, ζ)) =
    Sum.inr (j, ω) at hk
  by_cases hh : k = a ∨ k = b
  · rw [if_pos hh] at hk
    cases hk
  · rw [if_neg hh] at hk
    have hζ : ζ = ω := (Prod.mk.inj (Sum.inr.inj hk)).2
    simpa only [← hζ] using h s

end SFLean.Full.W.LTX034

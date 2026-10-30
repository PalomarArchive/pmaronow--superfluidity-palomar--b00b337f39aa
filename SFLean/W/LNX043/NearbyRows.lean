module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open scoped BigOperators Classical

namespace SFLean.Full.W.LNX043

def nearbyCells (v : Cell) : Finset Cell :=
  Fintype.piFinset (fun c => Finset.Icc (v c - 123) (v c + 123))

theorem mem_nearbyCells_of_distance_le (v u : Cell) (h : cellDistance v u ≤ 123) :
    u ∈ nearbyCells v := by
  apply Fintype.mem_piFinset.mpr
  intro c
  have hc : (v c - u c).natAbs ≤ 123 :=
    (Finset.le_sup (f := fun c => (v c - u c).natAbs) (Finset.mem_univ c)).trans h
  have hz : ((v c - u c).natAbs : ℤ) ≤ 123 := by exact_mod_cast hc
  rw [Int.natCast_natAbs] at hz
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem nearbyCells_card (v : Cell) : (nearbyCells v).card = 247 ^ 3 := by
  have hc (c : Fin 3) : (Finset.Icc (v c - 123) (v c + 123)).card = 247 := by
    rw [Int.card_Icc]
    have heq : v c + 123 + 1 - (v c - 123) = (247 : ℤ) := by omega
    rw [heq]
    rfl
  simp only [nearbyCells, Fintype.card_piFinset, hc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem anchor_table (p : Parameters) (E : Exposed p) (k : Row p)
    (hk : k ∈ rows p E) :
    ∃ v : ActiveCell p, v.val = anchor p E k ∧ k ∈ (E.2.2.1 v).entries := by
  have hex : ∃ v : ActiveCell p, k ∈ (E.2.2.1 v).entries := by
    simpa only [rows, retained, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] using hk
  refine ⟨hex.choose, ?_, hex.choose_spec⟩
  simp only [anchor, dite_eq_left hex]

theorem rows_at_anchor_subset (p : Parameters) (E : Exposed p) (v : ActiveCell p) :
    ((rows p E).filter (fun k => anchor p E k = v.val)) ⊆ (E.2.2.1 v).entries.toFinset := by
  intro k hk
  obtain ⟨hk, heq⟩ := Finset.mem_filter.mp hk
  obtain ⟨u, hu, hku⟩ := anchor_table p E k hk
  have huv : u = v := Subtype.ext (hu.trans heq)
  subst u
  exact List.mem_toFinset.mpr hku

theorem anchor_fiber_card_le (p : Parameters) (E : Exposed p) (hE : validTables p E)
    (A : Finset (Row p)) (hA : A ⊆ rows p E) (v : ActiveCell p) :
    (A.filter (fun k => anchor p E k = v.val)).card ≤ p.groups * p.perCell := by
  have hsub : A.filter (fun k => anchor p E k = v.val) ⊆
      (rows p E).filter (fun k => anchor p E k = v.val) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
  calc
    _ ≤ (E.2.2.1 v).entries.toFinset.card :=
      Finset.card_le_card (hsub.trans (rows_at_anchor_subset p E v))
    _ ≤ (E.2.2.1 v).entries.length := List.toFinset_card_le _
    _ ≤ p.groups * p.perCell := by
      rcases (hE.1 v).2 with hlen | hempty
      · exact hlen.le
      · simp only [hempty, List.length_nil, Nat.zero_le]

theorem NearbyRowsStatement_holds : SFLean.Full.NCRI.Local.NearbyRowsStatement := by
  intro p _ E hE i _
  let A := (rows p E).filter (fun k => cellDistance (anchor p E i) (anchor p E k) ≤ 123)
  have hA : A ⊆ rows p E := Finset.filter_subset _ _
  have himage : A.image (anchor p E) ⊆ nearbyCells (anchor p E i) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact mem_nearbyCells_of_distance_le _ _ (Finset.mem_filter.mp hk).2
  have hcard : (A.image (anchor p E)).card ≤ 247 ^ 3 := by
    simpa only [nearbyCells_card] using Finset.card_le_card himage
  calc
    A.card = ∑ v ∈ A.image (anchor p E), (A.filter (fun k => anchor p E k = v)).card :=
      Finset.card_eq_sum_card_image (anchor p E) A
    _ ≤ ∑ _v ∈ A.image (anchor p E), p.groups * p.perCell := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hv
      have hvactive : v ∈ active p := hkv ▸ (hE.2.2 k (hA hk)).2
      exact anchor_fiber_card_le p E hE A hA ⟨v, hvactive⟩
    _ = (A.image (anchor p E)).card * (p.groups * p.perCell) := by simp
    _ ≤ 247 ^ 3 * (p.groups * p.perCell) := Nat.mul_le_mul_right _ hcard
    _ = 247 ^ 3 * p.groups * p.perCell := (Nat.mul_assoc _ _ _).symm

end SFLean.Full.W.LNX043

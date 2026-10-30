module

public import SFLean.Full.Routes.StabilityNodes
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.ProdSigma

@[expose] public section

namespace SFLean.Full.W.RTW115

open SFLean.Full.Routes

/-- The occurrence count is the length of the filtered list of occurrence pairs. -/
theorem encounter_eq_length_filter_product (K R : ℕ) (P Q : List (Cell K)) :
    encounter R P Q =
      ((P ×ˢ Q).filter fun e => SFLean.Full.Routes.dist e.1 e.2 ≤ R).length := by
  induction P with
  | nil => simp [encounter]
  | cons x P ih =>
    simpa only [encounter, List.map_cons, List.sum_cons, List.product_cons,
      List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def] using
      congrArg ((Q.filter fun y => SFLean.Full.Routes.dist x y ≤ R).length + ·) ih

/-- Restricting to finite sets of visited cells cannot increase the occurrence count. -/
theorem filtered_pair_card_le_encounter {K : ℕ} (R : ℕ) (P Q : List (Cell K))
    (S T : Finset (Cell K)) (hS : S ⊆ P.toFinset) (hT : T ⊆ Q.toFinset) :
    ((S ×ˢ T).filter fun e => SFLean.Full.Routes.dist e.1 e.2 ≤ R).card ≤
      encounter R P Q := by
  classical
  let L := (P ×ˢ Q).filter fun e => SFLean.Full.Routes.dist e.1 e.2 ≤ R
  have hsub : ((S ×ˢ T).filter fun e => SFLean.Full.Routes.dist e.1 e.2 ≤ R) ⊆
      L.toFinset := by
    rintro ⟨x, y⟩ h
    rcases Finset.mem_filter.mp h with ⟨hxy, hd⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    simpa only [L, List.mem_toFinset, List.mem_filter, List.mem_product,
      decide_eq_true_eq] using
      And.intro (And.intro (List.mem_toFinset.mp (hS hx))
        (List.mem_toFinset.mp (hT hy))) hd
  calc
    _ ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L
    _ = encounter R P Q := (encounter_eq_length_filter_product K R P Q).symm

theorem NominalPairInjectionStatement_holds :
    SFLean.Full.Routes.NominalPairInjectionStatement := by
  intro K R P Q γ γ' _ _
  exact filtered_pair_card_le_encounter R P Q _ _
    Finset.inter_subset_right Finset.inter_subset_right

end SFLean.Full.W.RTW115

module

public import SFLean.W.RTW036.Traversal
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW036

open SFLean.Full.Routes
open scoped BigOperators

def traceLists {K : ℕ} (r : ℕ) : ℕ → Cell K → Finset (List (Cell K))
  | 0, x => {[x]}
  | n+1, x => (stepChoices r x).biUnion fun y => (traceLists r n y).image (List.cons x)

theorem traceLists_card_le {K : ℕ} (r n : ℕ) (x : Cell K) :
    (traceLists r n x).card ≤ ((2*r+1)^3)^n := by
  induction n generalizing x with
  | zero => simp [traceLists]
  | succ n ih =>
    calc
      _ ≤ ∑ y ∈ stepChoices r x, ((traceLists r n y).image (List.cons x)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ stepChoices r x, ((2*r+1)^3)^n :=
        Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (ih y)
      _ = (stepChoices r x).card * ((2*r+1)^3)^n := by simp
      _ ≤ (2*r+1)^3 * ((2*r+1)^3)^n :=
        Nat.mul_le_mul_right _ (stepChoices_card_le r x)
      _ = ((2*r+1)^3)^(n+1) := (pow_succ' _ _).symm

theorem walk_support_mem_traceLists {K r : ℕ} {x y : Cell K}
    (w : (rangeGraph r).Walk x y) :
    w.support ∈ traceLists r w.length x := by
  induction w with
  | nil => simp [traceLists]
  | @cons a b c hab w ih =>
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons, traceLists]
    refine Finset.mem_biUnion.mpr ⟨b, mem_stepChoices r a b hab.2, ?_⟩
    exact Finset.mem_image.mpr ⟨w.support, ih, rfl⟩

def visitedAnimals {K : ℕ} (r n : ℕ) (x : Cell K) : Finset (Finset (Cell K)) :=
  (traceLists r n x).image List.toFinset

theorem animalFamily_subset_visited {K r m : ℕ} (x : Cell K) :
    animalFamily r m x ⊆ (visitedAnimals r (2*(m-1)) x : Set (Finset (Cell K))) := by
  intro F hF
  obtain ⟨w, hlen, hsupp⟩ := animal_closed_cover hF
  apply Finset.mem_image.mpr
  refine ⟨w.support, ?_, hsupp⟩
  rw [← hlen]
  exact walk_support_mem_traceLists w

theorem AnimalCountStatement_holds : SFLean.Full.Routes.AnimalCountStatement := by
  intro K r m x _hK _hr _hm
  have hsub := animalFamily_subset_visited (r := r) (m := m) x
  refine ⟨(visitedAnimals r (2*(m-1)) x).finite_toSet.subset hsub, ?_⟩
  calc
    _ ≤ (visitedAnimals r (2*(m-1)) x : Set (Finset (Cell K))).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (visitedAnimals r (2*(m-1)) x).card := Set.ncard_coe_finset _
    _ ≤ (traceLists r (2*(m-1)) x).card := Finset.card_image_le
    _ ≤ ((2*r+1)^3)^(2*(m-1)) := traceLists_card_le r _ x
    _ = (2*r+1)^(6*(m-1)) := by
      rw [← pow_mul]
      congr 1
      omega

end SFLean.Full.W.RTW036

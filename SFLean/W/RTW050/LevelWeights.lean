module

public import SFLean.Full.Routes.DonorProofs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW050

theorem folded_time_step (K s : ℕ) :
    Nat.dist (min s (K-s)) (min (s+1) (K-(s+1))) ≤ 1 := by
  simp only [Nat.dist]
  omega

theorem winding_floor_step (K s : ℕ) (ω : WindingSeed K) (j : Fin 2) :
    (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω.2 j (min s (K-s))⌋).natAbs ≤ 1 := by
  have h := (velocityBounds_proved.2.2 ω.2 j 0).2.2
    (min (s+1) (K-(s+1))) (min s (K-s))
  have ht : (Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) : ℝ) ≤ 1 := by
    exact_mod_cast (show Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) ≤ 1 by
      rw [Nat.dist_comm]; exact folded_time_step K s)
  have hf := Int.floor_le (position ω.2 j (min (s+1) (K-(s+1))))
  have hg := Int.lt_floor_add_one (position ω.2 j (min (s+1) (K-(s+1))))
  have hf' := Int.floor_le (position ω.2 j (min s (K-s)))
  have hg' := Int.lt_floor_add_one (position ω.2 j (min s (K-s)))
  have ha := (abs_le.mp h).1
  have hb := (abs_le.mp h).2
  have hu : (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ : ℝ) -
      (⌊position ω.2 j (min s (K-s))⌋ : ℝ) < 2 := by linarith
  have hl : -2 < (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ : ℝ) -
      (⌊position ω.2 j (min s (K-s))⌋ : ℝ) := by linarith
  have hu' : ⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω.2 j (min s (K-s))⌋ < (2 : ℤ) := by exact_mod_cast hu
  have hl' : (-2 : ℤ) < ⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω.2 j (min s (K-s))⌋ := by exact_mod_cast hl
  omega

theorem refine_level_sum (K : ℕ) (s y z d e : ℤ)
    (hd : d.natAbs ≤ 1) (he : e.natAbs ≤ 1) (f : ZMod K → ℝ) :
    (((refine (ofInt ![s,y,z]) (ofInt ![s+1,y+d,z+e])).dropLast).map
      (fun x => f ((intCoord x 0 : ℤ) : ZMod K))).sum =
      f (s : ZMod K) + ((d.natAbs+e.natAbs : ℕ) : ℝ) * f ((s+1 : ℤ) : ZMod K) := by
  obtain ⟨hdlo, hdhi⟩ : -1 ≤ d ∧ d ≤ 1 := by omega
  obtain ⟨helo, hehi⟩ : -1 ≤ e ∧ e ≤ 1 := by omega
  interval_cases d <;> interval_cases e <;>
    norm_num [refine, axisTail, intCoord, ofInt, List.range_succ, add_sub_cancel_left,
      List.dropLast] <;> ring

theorem winding_refine_level_sum (K s : ℕ) (ω : WindingSeed K) (f : ZMod K → ℝ)
    (hf : ∀ t, 0 ≤ f t) :
    (((refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast).map
      (fun x => f ((intCoord x 0 : ℤ) : ZMod K))).sum ≤
      f (s : ZMod K) + 2 * f ((s+1 : ℕ) : ZMod K) := by
  let y := (ω.1.1.val : ℤ) + ⌊position ω.2 0 (min s (K-s))⌋
  let z := (ω.1.2.val : ℤ) + ⌊position ω.2 1 (min s (K-s))⌋
  let d := ⌊position ω.2 0 (min (s+1) (K-(s+1)))⌋ -
    ⌊position ω.2 0 (min s (K-s))⌋
  let e := ⌊position ω.2 1 (min (s+1) (K-(s+1)))⌋ -
    ⌊position ω.2 1 (min s (K-s))⌋
  have hb : windingBase K ω (s+1) = ofInt ![(s : ℤ)+1,y+d,z+e] := by
    dsimp [windingBase, y, z, d, e]
    congr 1 <;> push_cast <;> ring
  rw [hb]
  change (((refine (ofInt ![(s : ℤ),y,z]) _).dropLast).map _).sum ≤ _
  rw [refine_level_sum K s y z d e (winding_floor_step K s ω 0)
    (winding_floor_step K s ω 1) f]
  have hc : ((d.natAbs+e.natAbs : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (show d.natAbs+e.natAbs ≤ 2 from
      (Nat.add_le_add (winding_floor_step K s ω 0) (winding_floor_step K s ω 1)))
  push_cast at hc ⊢
  nlinarith [hf ((s : ZMod K)+1)]

theorem list_flat_weight {A B : Type*} (L : List A) (g : A → List B) (f : B → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem range_list_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ s ∈ Finset.range n, f s := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem winding_level_weight (K : ℕ) (ω : WindingSeed K) (f : ZMod K → ℝ)
    (hf : ∀ t, 0 ≤ f t) :
    ((winding K ω).map fun z => f (z.coord 0)).sum ≤
      3 * ∑ s : Fin K, f (s.val : ZMod K) := by
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => f (s : ZMod K)) K]
  simp only [winding, windingLift, SFLean.Full.Routes.segment, List.dropLast_concat,
    List.map_map]
  change (((List.range K).flatMap fun s =>
    (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast).map
      (fun x => f ((intCoord x 0 : ℤ) : ZMod K))).sum ≤ _
  rw [list_flat_weight, range_list_sum]
  have hshift : (∑ s ∈ Finset.range K, f ((s+1 : ℕ) : ZMod K)) =
      ∑ s ∈ Finset.range K, f (s : ZMod K) := by
    have h₁ := Finset.sum_range_succ (fun s : ℕ => f (s : ZMod K)) K
    have h₂ := Finset.sum_range_succ' (fun s : ℕ => f (s : ZMod K)) K
    have he : f (K : ZMod K) = f 0 := by simp
    rw [he] at h₁
    simp only [Nat.cast_zero] at h₂
    linarith
  calc
    _ ≤ ∑ s ∈ Finset.range K, (f (s : ZMod K) + 2*f ((s+1 : ℕ) : ZMod K)) :=
      Finset.sum_le_sum (fun s _ => winding_refine_level_sum K s ω f hf)
    _ = 3 * ∑ s ∈ Finset.range K, f (s : ZMod K) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
      ring

end SFLean.Full.W.RTW050

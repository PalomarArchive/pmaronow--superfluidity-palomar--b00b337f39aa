module

public import SFLean.Full.Routes.DonorProofs
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem floor_difference_le_one {a b : ℝ} (h : |a-b| ≤ 1/2) :
    (⌊a⌋-⌊b⌋).natAbs ≤ 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hhi := Int.floor_mono (show a ≤ b+1 by linarith)
  have hlo := Int.floor_mono (show b ≤ a+1 by linarith)
  rw [Int.floor_add_one] at hhi hlo
  have hab : |⌊a⌋-⌊b⌋| ≤ (1:ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  rw [← Int.natCast_natAbs] at hab
  exact_mod_cast hab

theorem folded_floor_step (K : ℕ) (ω : WindingSeed K) (s : ℕ) (hs : s < K) (j : Fin 2) :
    (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋-
      ⌊position ω.2 j (min s (K-s))⌋).natAbs ≤ 1 := by
  apply floor_difference_le_one
  have hv := (velocityBounds_proved.2.2 ω.2 j 0).2.2
    (min (s+1) (K-(s+1))) (min s (K-s))
  have hd : Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) ≤ 1 := by
    unfold Nat.dist
    omega
  have hd' : (Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) : ℝ) ≤ 1 := by exact_mod_cast hd
  linarith

theorem refine_length (x y : Vertex) :
    (refine x y).length = 1 + (intCoord y 0-intCoord x 0).natAbs +
      (intCoord y 1-intCoord x 1).natAbs + (intCoord y 2-intCoord x 2).natAbs := by
  simp [refine, axisTail, intCoord, ofInt, Nat.add_comm, Nat.add_assoc]

theorem winding_refine_length (K : ℕ) (ω : WindingSeed K) (s : ℕ) (hs : s < K) :
    ((refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast).length ≤ 3 := by
  have h0 := folded_floor_step K ω s hs 0
  have h1 := folded_floor_step K ω s hs 1
  rw [List.length_dropLast, refine_length]
  have heq (r a b : ℤ) : r+a-(r+b) = a-b := by omega
  simp [windingBase, intCoord, ofInt, heq]
  omega

theorem winding_length_upper (K : ℕ) (ω : WindingSeed K) : (winding K ω).length ≤ 3*K := by
  let f := fun s => (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast
  have hb : ∀ a ∈ ((List.range K).map fun s => (f s).length), a ≤ 3 := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact winding_refine_length K ω s (List.mem_range.mp hs)
  have hsum := List.sum_le_length_nsmul ((List.range K).map fun s => (f s).length) 3 hb
  simpa [winding, windingLift, SFLean.Full.Routes.segment, List.length_flatMap, f, mul_comm] using hsum

end SFLean.Full.W.RTW082

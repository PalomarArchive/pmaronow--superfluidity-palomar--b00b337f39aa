module

public import SFLean.Full.Routes.NominalNodes
public import SFLean.Full.Routes.DonorProofs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Range

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped BigOperators

namespace SFLean.Full.W.RTW042

lemma floor_increment {a b : ℝ} (h : |a-b| ≤ 1/2) :
    (⌊a⌋-⌊b⌋).natAbs ≤ 1 := by
  have h₁ := Int.floor_mono (show a ≤ b + 1 by have := (abs_le.mp h).2; linarith)
  have h₂ := Int.floor_mono (show b ≤ a + 1 by have := (abs_le.mp h).1; linarith)
  rw [Int.floor_add_one] at h₁ h₂
  have hab : -1 ≤ ⌊a⌋-⌊b⌋ ∧ ⌊a⌋-⌊b⌋ ≤ 1 := by omega
  omega

lemma folded_index_dist (K s : ℕ) (hs : s < K) :
    Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) ≤ 1 := by
  unfold Nat.dist
  omega

lemma winding_floor_increment (K : ℕ) (ω : WindingSeed K) (j : Fin 2)
    (s : ℕ) (hs : s < K) :
    (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω.2 j (min s (K-s))⌋).natAbs ≤ 1 := by
  apply floor_increment
  have hv := (velocityBounds_proved.2.2 ω.2 j 0).2.2
    (min (s+1) (K-(s+1))) (min s (K-s))
  have hd : (Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) : ℝ) ≤ 1 := by
    exact_mod_cast folded_index_dist K s hs
  linarith

lemma winding_base_step (K : ℕ) (ω : WindingSeed K) (s : ℕ) (hs : s < K) :
    intCoord (windingBase K ω (s+1)) 0 - intCoord (windingBase K ω s) 0 = 1 ∧
    (intCoord (windingBase K ω (s+1)) 1 - intCoord (windingBase K ω s) 1).natAbs ≤ 1 ∧
    (intCoord (windingBase K ω (s+1)) 2 - intCoord (windingBase K ω s) 2).natAbs ≤ 1 := by
  simp only [windingBase, intCoord, ofInt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Nat.cast_add, Nat.cast_one]
  constructor
  · ring
  constructor
  · convert winding_floor_increment K ω 0 s hs using 1
    congr 1
    ring
  · convert winding_floor_increment K ω 1 s hs using 1
    congr 1
    ring

lemma refine_length (x y : Vertex) :
    (refine x y).length = 1 + (intCoord y 0-intCoord x 0).natAbs +
      (intCoord y 1-intCoord x 1).natAbs + (intCoord y 2-intCoord x 2).natAbs := by
  simp [refine, axisTail, Nat.add_comm, Nat.add_assoc]

lemma winding_refine_length (K : ℕ) (ω : WindingSeed K) (s : ℕ) (hs : s < K) :
    1 ≤ (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast.length ∧
    (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast.length ≤ 3 := by
  obtain ⟨h0,h1,h2⟩ := winding_base_step K ω s hs
  rw [List.length_dropLast, refine_length, h0]
  norm_num only [Int.natAbs_one]
  omega

lemma flatMap_length_bounds (n : ℕ) (f : ℕ → List Vertex)
    (h : ∀ s < n, 1 ≤ (f s).length ∧ (f s).length ≤ 3) :
    n ≤ ((List.range n).flatMap f).length ∧
    ((List.range n).flatMap f).length ≤ 3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n (by omega)
    have hi := ih (fun s hs => h s (by omega))
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append]
    omega

lemma winding_length_bounds (K : ℕ) (ω : WindingSeed K) :
    K ≤ (winding K ω).length ∧ (winding K ω).length ≤ 3*K := by
  simpa [winding, windingLift, SFLean.Full.Routes.segment] using
    flatMap_length_bounds K
      (fun s => (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast)
      (fun s hs => winding_refine_length K ω s hs)

end SFLean.Full.W.RTW042

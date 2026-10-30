module

public import SFLean.Full.Routes.Skeletons
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SFLean.Full.W.RTW049

open SFLean.Full.Routes

theorem signed_step_bounds (d : ℤ) (k : ℕ) (hk : k < d.natAbs) :
    min 0 d ≤ d.sign * ((k : ℤ) + 1) ∧ d.sign * ((k : ℤ) + 1) ≤ max 0 d := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [Int.sign_eq_neg_one_of_neg hd, neg_one_mul]
    have ha : (d.natAbs : ℤ) = -d := by omega
    constructor <;> omega
  · subst d
    simp at hk
  · rw [Int.sign_eq_one_of_pos hd, one_mul]
    have ha : (d.natAbs : ℤ) = d := by omega
    constructor <;> omega

theorem axisTail_box (x : Vertex) (i : Fin 3) (d : ℤ) (L U : Fin 3 → ℤ)
    (hx : ∀ j, L j ≤ intCoord x j ∧ intCoord x j ≤ U j)
    (hd : L i ≤ intCoord x i + d ∧ intCoord x i + d ≤ U i) :
    ∀ z ∈ axisTail x i d, ∀ j, L j ≤ intCoord z j ∧ intCoord z j ≤ U j := by
  intro z hz j
  simp [axisTail] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  have hb := signed_step_bounds d k hk
  change L j ≤ intCoord x j + (if j = i then d.sign * ((k : ℤ) + 1) else 0) ∧
    intCoord x j + (if j = i then d.sign * ((k : ℤ) + 1) else 0) ≤ U j
  by_cases hj : j = i
  · subst j
    simp only [ite_true]
    have hi := hx i
    constructor <;> omega
  · simpa [hj] using hx j

theorem refine_box (x y : Vertex) (L U : Fin 3 → ℤ)
    (hx : ∀ j, L j ≤ intCoord x j ∧ intCoord x j ≤ U j)
    (hy : ∀ j, L j ≤ intCoord y j ∧ intCoord y j ≤ U j) :
    ∀ z ∈ refine x y, ∀ j, L j ≤ intCoord z j ∧ intCoord z j ≤ U j := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have ha : ∀ j, L j ≤ intCoord a j ∧ intCoord a j ≤ U j := by
    intro j
    fin_cases j
    · simpa [a, intCoord, ofInt] using hy 0
    · simpa [a, intCoord, ofInt] using hx 1
    · simpa [a, intCoord, ofInt] using hx 2
  have hb : ∀ j, L j ≤ intCoord b j ∧ intCoord b j ≤ U j := by
    intro j
    fin_cases j
    · simpa [b, intCoord, ofInt] using hy 0
    · simpa [b, intCoord, ofInt] using hy 1
    · simpa [b, intCoord, ofInt] using hx 2
  intro z hz
  change z ∈ [x] ++ axisTail x 0 (intCoord y 0 - intCoord x 0) ++
    axisTail a 1 (intCoord y 1 - intCoord x 1) ++
    axisTail b 2 (intCoord y 2 - intCoord x 2) at hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | hz) | hz) | hz
  · exact hx
  · exact axisTail_box x 0 _ L U hx (by simpa using hy 0) z hz
  · apply axisTail_box a 1 _ L U ha ?_ z hz
    change L 1 ≤ intCoord x 1 + (intCoord y 1 - intCoord x 1) ∧
      intCoord x 1 + (intCoord y 1 - intCoord x 1) ≤ U 1
    have h := hy 1
    constructor <;> omega
  · apply axisTail_box b 2 _ L U hb ?_ z hz
    change L 2 ≤ intCoord x 2 + (intCoord y 2 - intCoord x 2) ∧
      intCoord x 2 + (intCoord y 2 - intCoord x 2) ≤ U 2
    have h := hy 2
    constructor <;> omega

theorem segment_box (n : ℕ) (b : ℕ → Vertex) (L U : Fin 3 → ℤ)
    (hb : ∀ s ≤ n, ∀ j, L j ≤ intCoord (b s) j ∧ intCoord (b s) j ≤ U j) :
    ∀ z ∈ segment n b, ∀ j, L j ≤ intCoord z j ∧ intCoord z j ≤ U j := by
  intro z hz
  simp only [SFLean.Full.Routes.segment, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · obtain ⟨s, hs, hz⟩ := List.mem_flatMap.mp hz
    have hs' := List.mem_range.mp hs
    exact refine_box (b s) (b (s+1)) L U (hb s (by omega)) (hb (s+1) (by omega)) z
      (List.mem_of_mem_dropLast hz)
  · exact hb n le_rfl

end SFLean.Full.W.RTW049

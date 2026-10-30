module

public import SFLean.W.RTW064.Metric
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW064

theorem intCoord_ofInt (f : Fin 3 → ℤ) (i : Fin 3) : intCoord (ofInt f) i = f i := rfl

theorem floor_close (a b : ℝ) (h : |a-b| ≤ 1/2) : |⌊a⌋ - ⌊b⌋| ≤ (1 : ℤ) := by
  have h := abs_le.mp h
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  have hupper : (⌊a⌋ : ℝ) - ⌊b⌋ < 2 := by linarith
  have hlower : -2 < (⌊a⌋ : ℝ) - ⌊b⌋ := by linarith
  have hupper' : ⌊a⌋ - ⌊b⌋ < (2 : ℤ) := by exact_mod_cast hupper
  have hlower' : (-2 : ℤ) < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast hlower
  exact abs_le.mpr (by omega)

theorem windingBase_step (K : ℕ) (ω : WindingSeed K) (s : ℕ) (i : Fin 3) :
    |intCoord (windingBase K ω (s+1)) i - intCoord (windingBase K ω s) i| ≤ 1 := by
  have ht : Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) ≤ 1 := by
    simp only [Nat.dist]
    omega
  have hp (j : Fin 2) :
      |position ω.2 j (min (s+1) (K-(s+1))) - position ω.2 j (min s (K-s))| ≤ 1/2 := by
    have h := (velocityBounds_proved.2.2 ω.2 j 0).2.2
      (min (s+1) (K-(s+1))) (min s (K-s))
    have ht' : (Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) : ℝ) ≤ 1 := by
      exact_mod_cast ht
    linarith
  fin_cases i
  · simp [windingBase, intCoord_ofInt]
  · simpa [windingBase, intCoord_ofInt] using floor_close _ _ (hp 0)
  · simpa [windingBase, intCoord_ofInt] using floor_close _ _ (hp 1)

theorem axisTail_eq_map (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisTail x i d = (List.range d.natAbs).map (fun k : ℕ =>
      ofInt fun j => intCoord x j + if j = i then Int.sign d * ((k : ℤ)+1) else 0) := by
  simp only [axisTail, bind_pure_comp]
  change List.map _ (List.map _ _) = _
  rw [List.map_map]
  rfl

theorem axisTail_info (x : Vertex) (i : Fin 3) (d : ℤ) (hd : |d| ≤ 1)
    (z : Vertex) (hz : z ∈ axisTail x i d) :
    (∀ j, j ≠ i → intCoord z j = intCoord x j) ∧
      |intCoord z i - intCoord x i| ≤ 1 := by
  rw [axisTail_eq_map] at hz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
  have hk' := List.mem_range.mp hk
  have hd' := abs_le.mp hd
  have hdabs : d.natAbs ≤ 1 := by omega
  have hk0 : k = 0 := by omega
  subst k
  constructor
  · intro j hji
    simp [intCoord_ofInt, hji]
  · have he : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    rcases he with rfl | rfl | rfl <;> simp [intCoord_ofInt]

theorem refine_close (x y : Vertex)
    (hxy : ∀ i, |intCoord y i - intCoord x i| ≤ 1)
    (z : Vertex) (hz : z ∈ refine x y) :
    ∀ i, |intCoord z i - intCoord x i| ≤ 1 := by
  simp only [refine, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | hz) | hz) | hz
  · intro i
    simp
  · obtain ⟨he,hi⟩ := axisTail_info _ _ _ (hxy 0) z hz
    intro i
    by_cases h : i = 0
    · simpa only [h] using hi
    · rw [he i h]
      simp
  · obtain ⟨he,hi⟩ := axisTail_info _ _ _ (hxy 1) z hz
    intro i
    fin_cases i
    · change |intCoord z 0 - intCoord x 0| ≤ 1
      rw [he 0 (by decide)]
      simpa [intCoord_ofInt] using hxy 0
    · simpa [intCoord_ofInt] using hi
    · change |intCoord z 2 - intCoord x 2| ≤ 1
      rw [he 2 (by decide)]
      simp [intCoord_ofInt]
  · obtain ⟨he,hi⟩ := axisTail_info _ _ _ (hxy 2) z hz
    intro i
    fin_cases i
    · change |intCoord z 0 - intCoord x 0| ≤ 1
      rw [he 0 (by decide)]
      simpa [intCoord_ofInt] using hxy 0
    · change |intCoord z 1 - intCoord x 1| ≤ 1
      rw [he 1 (by decide)]
      simpa [intCoord_ofInt] using hxy 1
    · simpa [intCoord_ofInt] using hi

theorem refine_dropLast_length (x y : Vertex)
    (hxy : ∀ i, |intCoord y i - intCoord x i| ≤ 1) :
    (refine x y).dropLast.length ≤ 3 := by
  have h (i : Fin 3) : (intCoord y i - intCoord x i).natAbs ≤ 1 := by
    have hi := abs_le.mp (hxy i)
    omega
  simp only [List.length_dropLast, refine, List.length_append, List.length_singleton,
    axisTail_eq_map, List.length_map, List.length_range]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  omega

theorem winding_eq_flatMap (K : ℕ) (ω : WindingSeed K) :
    winding K ω = ((List.range K).flatMap
      (fun s => (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast)).map
        (project K) := by
  simp [winding, windingLift, SFLean.Full.Routes.segment]

end SFLean.Full.W.RTW064

module

public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW044
open SFLean.Full.Routes

theorem floor_sub_natAbs_le_one (x y : ℝ) (h : |x-y| ≤ 1) :
    (⌊x⌋-⌊y⌋).natAbs ≤ 1 := by
  have hxy : ⌊x⌋ ≤ ⌊y⌋ + 1 := by
    calc
      ⌊x⌋ ≤ ⌊y+1⌋ := Int.floor_mono (by linarith [(abs_le.mp h).2])
      _ = ⌊y⌋ + 1 := Int.floor_add_one y
  have hyx : ⌊y⌋ ≤ ⌊x⌋ + 1 := by
    calc
      ⌊y⌋ ≤ ⌊x+1⌋ := Int.floor_mono (by linarith [(abs_le.mp h).1])
      _ = ⌊x⌋ + 1 := Int.floor_add_one x
  omega

theorem folded_floor_increment (K s : ℕ) (ω : WindingSeed K) (j : Fin 2) :
    (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω.2 j (min s (K-s))⌋).natAbs ≤ 1 := by
  have hd : Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) ≤ 1 := by
    unfold Nat.dist
    omega
  have hp := (velocityBounds_proved.2.2 ω.2 j 0).2.2
    (min (s+1) (K-(s+1))) (min s (K-s))
  have hd' : (Nat.dist (min (s+1) (K-(s+1))) (min s (K-s)) : ℝ) ≤ 1 := by
    exact_mod_cast hd
  apply floor_sub_natAbs_le_one
  linarith

theorem windingBase_level (K s : ℕ) (ω : WindingSeed K) :
    intCoord (windingBase K ω s) 0 = s := by
  simp [windingBase, intCoord, ofInt]

theorem windingBase_increment (K s : ℕ) (ω : WindingSeed K) :
    (intCoord (windingBase K ω (s+1)) 1 -
      intCoord (windingBase K ω s) 1).natAbs ≤ 1 ∧
    (intCoord (windingBase K ω (s+1)) 2 -
      intCoord (windingBase K ω s) 2).natAbs ≤ 1 := by
  constructor
  · simpa [windingBase, intCoord, ofInt] using folded_floor_increment K s ω 0
  · simpa [windingBase, intCoord, ofInt] using folded_floor_increment K s ω 1

theorem vertex_dist_le_one (x y : Vertex)
    (h : ∀ i, (intCoord x i-intCoord y i).natAbs ≤ 1) : dist x y ≤ 1 := by
  apply Finset.sup_le
  intro i hi
  exact h i

theorem vertex_dist_self (x : Vertex) : dist x x ≤ 1 := by
  apply vertex_dist_le_one
  intro i
  simp

theorem axisTail_short (x : Vertex) (i : Fin 3) (d : ℤ) (hd : d.natAbs ≤ 1) :
    axisTail x i d = if d = 0 then [] else
      [ofInt fun j => intCoord x j + if j = i then d else 0] := by
  have h : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases h with rfl | rfl | rfl <;> simp [axisTail]

theorem axisTail_toward (x y : Vertex) (i : Fin 3)
    (h : ∀ j, j ≠ i → intCoord x j = intCoord y j)
    (hd : (intCoord y i-intCoord x i).natAbs ≤ 1) :
    axisTail x i (intCoord y i-intCoord x i) =
      if intCoord y i = intCoord x i then [] else [y] := by
  rw [axisTail_short x i _ hd]
  have he : (ofInt fun j => intCoord x j +
      if j = i then intCoord y i-intCoord x i else 0) = y := by
    change ofInt _ = ofInt (fun j => intCoord y j)
    congr 1
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj, h j hj]
  simp only [sub_eq_zero, he]

theorem refine_short_form (x y : Vertex) (hx : intCoord y 0 = intCoord x 0 + 1)
    (h1 : (intCoord y 1-intCoord x 1).natAbs ≤ 1)
    (h2 : (intCoord y 2-intCoord x 2).natAbs ≤ 1) :
    let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
    let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
    refine x y = x :: a :: ((if intCoord y 1 = intCoord x 1 then [] else [b]) ++
      (if intCoord y 2 = intCoord x 2 then [] else [y])) := by
  classical
  dsimp only
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  have h0 : intCoord y 0-intCoord x 0 = 1 := by omega
  have ea : axisTail x 0 (intCoord y 0-intCoord x 0) = [a] := by
    rw [h0, axisTail_short x 0 1 (by norm_num)]
    simp only [one_ne_zero, ite_false]
    congr 2
    funext i
    fin_cases i
    · change intCoord x 0 + 1 = intCoord y 0
      omega
    · change intCoord x 1 + 0 = intCoord x 1
      omega
    · change intCoord x 2 + 0 = intCoord x 2
      omega
  have eb : axisTail a 1 (intCoord y 1-intCoord x 1) =
      if intCoord y 1 = intCoord x 1 then [] else [b] := by
    have hh : ∀ j, j ≠ (1 : Fin 3) → intCoord a j = intCoord b j := by
      intro j hj
      fin_cases j
      · rfl
      · exact (hj rfl).elim
      · rfl
    rw [show intCoord x 1 = intCoord a 1 from rfl]
    rw [show intCoord y 1 = intCoord b 1 from rfl,
      axisTail_toward a b 1 hh (by exact h1)]
  have ec : axisTail b 2 (intCoord y 2-intCoord x 2) =
      if intCoord y 2 = intCoord x 2 then [] else [y] := by
    have hh : ∀ j, j ≠ (2 : Fin 3) → intCoord b j = intCoord y j := by
      intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact (hj rfl).elim
    rw [show intCoord x 2 = intCoord b 2 from rfl,
      axisTail_toward b y 2 hh (by exact h2)]
  change [x] ++ axisTail x 0 _ ++ axisTail a 1 _ ++ axisTail b 2 _ = _
  rw [ea, eb, ec]
  simp [a, b]

theorem refine_remainder (x y : Vertex) (hx : intCoord y 0 = intCoord x 0 + 1)
    (h1 : (intCoord y 1-intCoord x 1).natAbs ≤ 1)
    (h2 : (intCoord y 2-intCoord x 2).natAbs ≤ 1) :
    ∃ q : List Vertex, (refine x y).dropLast = x :: q ∧ q.length ≤ 2 ∧
      ∀ z ∈ q, intCoord z 0 = intCoord y 0 ∧ dist z y ≤ 1 := by
  classical
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  let tail := a :: ((if intCoord y 1 = intCoord x 1 then [] else [b]) ++
    (if intCoord y 2 = intCoord x 2 then [] else [y]))
  have ha : intCoord a 0 = intCoord y 0 ∧ dist a y ≤ 1 := by
    refine ⟨rfl, vertex_dist_le_one a y ?_⟩
    intro i
    fin_cases i
    · change (intCoord y 0 - intCoord y 0).natAbs ≤ 1
      omega
    · change (intCoord x 1 - intCoord y 1).natAbs ≤ 1
      omega
    · change (intCoord x 2 - intCoord y 2).natAbs ≤ 1
      omega
  have hb : intCoord b 0 = intCoord y 0 ∧ dist b y ≤ 1 := by
    refine ⟨rfl, vertex_dist_le_one b y ?_⟩
    intro i
    fin_cases i
    · change (intCoord y 0 - intCoord y 0).natAbs ≤ 1
      omega
    · change (intCoord y 1 - intCoord y 1).natAbs ≤ 1
      omega
    · change (intCoord x 2 - intCoord y 2).natAbs ≤ 1
      omega
  have htlen : tail.length ≤ 3 := by
    dsimp [tail]
    split_ifs <;> simp
  have htmem : ∀ z ∈ tail, intCoord z 0 = intCoord y 0 ∧ dist z y ≤ 1 := by
    intro z hz
    change z ∈ a :: _ at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · rcases List.mem_append.mp hz with hz | hz
      · by_cases he : intCoord y 1 = intCoord x 1
        · simp only [ite_eq_left he, List.not_mem_nil] at hz
        · have heq : z = b := by simpa only [ite_eq_right he, List.mem_singleton] using hz
          subst z
          exact hb
      · by_cases he : intCoord y 2 = intCoord x 2
        · simp only [ite_eq_left he, List.not_mem_nil] at hz
        · have heq : z = y := by simpa only [ite_eq_right he, List.mem_singleton] using hz
          subst z
          exact ⟨rfl, vertex_dist_self y⟩
  refine ⟨tail.dropLast, ?_, ?_, ?_⟩
  · rw [refine_short_form x y hx h1 h2]
    change (x :: tail).dropLast = x :: tail.dropLast
    exact List.dropLast_cons_of_ne_nil (by simp [tail])
  · rw [List.length_dropLast]
    omega
  · intro z hz
    exact htmem z (List.mem_of_mem_dropLast hz)

end SFLean.Full.W.RTW044

module

-- Reused proof work from RTW047.
public import SFLean.Full.Routes.NominalNodes
public import OAI.Analysis.HardSphere.Paths.NearPotential

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW047

theorem perturb_increment (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ)
    (hs : s < n) : |perturb n ω j (s+1) - perturb n ω j s| ≤ 1 := by
  have hp := OAI.HardSphere.DyadicSkeleton.position_lipschitz ω j
    (min (s+1) (n-(s+1))) (min s (n-s))
  have hf := OAI.HardSphere.DyadicSkeleton.fold_time_lipschitz n (s+1) s
    (by omega) (by omega)
  have ht : |((s+1 : ℕ) : ℝ) - s| = 1 := by
    push_cast
    norm_num
  rw [ht] at hf
  change |position ω j (min (s+1) (n-(s+1))) -
    position ω j (min s (n-s))| ≤ _ at hp
  have hp' : |position ω j (min (s+1) (n-(s+1))) -
      position ω j (min s (n-s))| ≤ 1/2 := by linarith
  have h1 := Int.floor_le (position ω j (min (s+1) (n-(s+1))) / 8)
  have h2 := Int.lt_floor_add_one (position ω j (min (s+1) (n-(s+1))) / 8)
  have h3 := Int.floor_le (position ω j (min s (n-s)) / 8)
  have h4 := Int.lt_floor_add_one (position ω j (min s (n-s)) / 8)
  obtain ⟨hl, hu⟩ := abs_le.mp hp'
  unfold perturb
  apply abs_le.mpr
  constructor
  · by_contra h
    have hz : (⌊position ω j (min s (n-s)) / 8⌋ : ℤ) -
        ⌊position ω j (min (s+1) (n-(s+1))) / 8⌋ ≥ 2 := by omega
    have hr : (2 : ℝ) ≤ (⌊position ω j (min s (n-s)) / 8⌋ : ℝ) -
        (⌊position ω j (min (s+1) (n-(s+1))) / 8⌋ : ℝ) := by exact_mod_cast hz
    linarith
  · by_contra h
    have hz : (⌊position ω j (min (s+1) (n-(s+1))) / 8⌋ : ℤ) -
        ⌊position ω j (min s (n-s)) / 8⌋ ≥ 2 := by omega
    have hr : (2 : ℝ) ≤ (⌊position ω j (min (s+1) (n-(s+1))) / 8⌋ : ℝ) -
        (⌊position ω j (min s (n-s)) / 8⌋ : ℝ) := by exact_mod_cast hz
    linarith

def bend (x y : Vertex) : Vertex := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
def bend2 (x y : Vertex) : Vertex := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]

theorem axisTail_length (x : Vertex) (i : Fin 3) (d : ℤ) :
    (axisTail x i d).length = d.natAbs := by simp [axisTail]

theorem axisTail_map (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisTail x i d = (List.range d.natAbs).map (fun k : ℕ =>
      ofInt fun j => intCoord x j + if j = i then Int.sign d * ((k : ℤ)+1) else 0) := by
  simp [axisTail, ← List.map_eq_flatMap, List.map_map]

theorem axis_offset (d : ℤ) (k : ℕ) (hk : k < d.natAbs) :
    min 0 d ≤ Int.sign d * ((k : ℤ)+1) ∧
      Int.sign d * ((k : ℤ)+1) ≤ max 0 d := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [Int.sign_eq_neg_one_of_neg hd, min_eq_right (le_of_lt hd),
      max_eq_left (le_of_lt hd)]
    have ha : (d.natAbs : ℤ) = -d := by omega
    omega
  · subst d
    simp at hk
  · rw [Int.sign_eq_one_of_pos hd, min_eq_left (le_of_lt hd),
      max_eq_right (le_of_lt hd)]
    have ha : (d.natAbs : ℤ) = d := by omega
    omega

theorem axisTail_other (x : Vertex) (i j : Fin 3) (d : ℤ) (hij : j ≠ i)
    (z : Vertex) (hz : z ∈ axisTail x i d) : intCoord z j = intCoord x j := by
  rw [axisTail_map] at hz
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
  change intCoord x j + (if j = i then Int.sign d * ((k : ℤ)+1) else 0) = intCoord x j
  simp [hij]

theorem axisTail_between (x : Vertex) (i : Fin 3) (d : ℤ)
    (z : Vertex) (hz : z ∈ axisTail x i d) :
    min (intCoord x i) (intCoord x i+d) ≤ intCoord z i ∧
      intCoord z i ≤ max (intCoord x i) (intCoord x i+d) := by
  rw [axisTail_map] at hz
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
  have ho := axis_offset d k (List.mem_range.mp hk)
  simp only [intCoord, ofInt, ite_eq_left]
  omega

theorem refine_form (x y : Vertex) (h : (intCoord y 0-intCoord x 0).natAbs = 1) :
    refine x y = x :: bend x y ::
      (axisTail (bend x y) 1 (intCoord y 1-intCoord x 1) ++
        axisTail (bend2 x y) 2 (intCoord y 2-intCoord x 2)) := by
  have hs : Int.sign (intCoord y 0-intCoord x 0) = intCoord y 0-intCoord x 0 := by
    have hh := Int.sign_mul_natAbs (intCoord y 0-intCoord x 0)
    simpa [h] using hh
  have ha : axisTail x 0 (intCoord y 0-intCoord x 0) = [bend x y] := by
    simp only [axisTail_map, h, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, Nat.cast_zero, zero_add, mul_one, hs]
    congr 1
    apply congrArg Cell.mk
    funext i
    change (intCoord x i + if i = 0 then intCoord y 0-intCoord x 0 else 0) =
      ![intCoord y 0, intCoord x 1, intCoord x 2] i
    fin_cases i <;> simp
  simp [refine, ha, bend, bend2]

theorem areaBase_steps (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ)
    (hs : s < H/64) :
    (intCoord (areaBase H ω b (s+1)) 0-intCoord (areaBase H ω b s) 0).natAbs = 1 ∧
    |intCoord (areaBase H ω b (s+1)) 1-intCoord (areaBase H ω b s) 1| ≤ 3 ∧
    |intCoord (areaBase H ω b (s+1)) 2-intCoord (areaBase H ω b s) 2| ≤ 1 := by
  have hd := abs_le.mp (perturb_increment (H/64) (ω.2 b) 0 s hs)
  have he := abs_le.mp (perturb_increment (H/64) (ω.2 b) 1 s hs)
  fin_cases b <;> norm_num [areaBase, intCoord, ofInt, abs_le] at * <;> omega

theorem refine_tail_level (x y : Vertex)
    (h : (intCoord y 0-intCoord x 0).natAbs = 1)
    (z : Vertex) (hz : z ∈ (refine x y).tail) : intCoord z 0 = intCoord y 0 := by
  rw [refine_form x y h] at hz
  simp only [List.tail_cons, List.mem_cons, List.mem_append] at hz
  rcases hz with rfl | hz | hz
  · rfl
  · simpa [bend, ofInt, intCoord] using
      axisTail_other (bend x y) 1 0 _ (by decide) z hz
  · simpa [bend2, ofInt, intCoord] using
      axisTail_other (bend2 x y) 2 0 _ (by decide) z hz

theorem refine_tail_length (x y : Vertex)
    (h : (intCoord y 0-intCoord x 0).natAbs = 1)
    (h1 : |intCoord y 1-intCoord x 1| ≤ 3)
    (h2 : |intCoord y 2-intCoord x 2| ≤ 1) : (refine x y).tail.length ≤ 5 := by
  rw [refine_form x y h]
  simp only [List.tail_cons, List.length_cons, List.length_append, axisTail_length]
  rw [abs_le] at h1 h2
  omega

theorem refine_between (x y z : Vertex) (hz : z ∈ refine x y) (i : Fin 3) :
    min (intCoord x i) (intCoord y i) ≤ intCoord z i ∧
      intCoord z i ≤ max (intCoord x i) (intCoord y i) := by
  simp only [refine, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | hz) | hz) | hz
  · omega
  · have hb := axisTail_between x 0 _ z hz
    have h1 := axisTail_other x 0 1 _ (by decide) z hz
    have h2 := axisTail_other x 0 2 _ (by decide) z hz
    fin_cases i <;> simp_all
  · change z ∈ axisTail (bend x y) 1 _ at hz
    have hb := axisTail_between (bend x y) 1 _ z hz
    have h0 := axisTail_other (bend x y) 1 0 _ (by decide) z hz
    have h2 := axisTail_other (bend x y) 1 2 _ (by decide) z hz
    fin_cases i <;> simp_all [bend, intCoord, ofInt] <;> omega
  · change z ∈ axisTail (bend2 x y) 2 _ at hz
    have hb := axisTail_between (bend2 x y) 2 _ z hz
    have h0 := axisTail_other (bend2 x y) 2 0 _ (by decide) z hz
    have h1 := axisTail_other (bend2 x y) 2 1 _ (by decide) z hz
    fin_cases i <;> simp_all [bend2, intCoord, ofInt] <;> omega

theorem refine_distance (x y : Vertex) (D : ℕ)
    (h : ∀ i, |intCoord y i-intCoord x i| ≤ (D : ℤ))
    (z : Vertex) (hz : z ∈ refine x y) : dist z y ≤ D := by
  apply Finset.sup_le
  intro i hi
  have hb := refine_between x y z hz i
  have hd := abs_le.mp (h i)
  change (intCoord z i-intCoord y i).natAbs ≤ D
  omega

theorem area_refine_distance (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ)
    (hs : s < H/64) (z : Vertex)
    (hz : z ∈ (refine (areaBase H ω b s) (areaBase H ω b (s+1))).drop 1) :
    dist z (areaBase H ω b (s+1)) ≤ 3 := by
  obtain ⟨h0,h1,h2⟩ := areaBase_steps H ω b s hs
  have h0' := congrArg (fun n : ℕ => (n : ℤ)) h0
  rw [Int.natCast_natAbs] at h0'
  apply refine_distance _ _ 3 _ z (List.mem_of_mem_drop hz)
  intro i
  fin_cases i
  · change |intCoord (areaBase H ω b (s+1)) 0-intCoord (areaBase H ω b s) 0| ≤ 3
    omega
  · exact h1
  · exact h2.trans (by norm_num)

end SFLean.Full.Routes.Fix.Reuse.RTW047

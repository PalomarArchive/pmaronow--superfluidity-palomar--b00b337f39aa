module

public import SFLean.Full.Routes.DonorProofs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.RTW065
open SFLean.Full.Routes

theorem intCoord_ofInt (v : Fin 3 → ℤ) (i : Fin 3) :
    intCoord (ofInt v) i = v i := rfl

theorem dist_le_iff (x y : Vertex) (r : ℕ) :
    dist x y ≤ r ↔ ∀ i, (intCoord x i - intCoord y i).natAbs ≤ r := by
  change (Finset.univ.sup fun i => (intCoord x i - intCoord y i).natAbs) ≤ r ↔
    ∀ i, (intCoord x i - intCoord y i).natAbs ≤ r
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

theorem dist_comm (x y : Vertex) : dist x y = dist y x := by
  unfold Routes.dist
  apply Finset.sup_congr rfl
  intro i hi
  change (intCoord x i - intCoord y i).natAbs = (intCoord y i - intCoord x i).natAbs
  rw [show intCoord x i - intCoord y i = -(intCoord y i - intCoord x i) by omega,
    Int.natAbs_neg]

theorem dist_triangle (x y z : Vertex) : dist x z ≤ dist x y + dist y z := by
  apply (dist_le_iff _ _ _).2
  intro i
  calc
    _ = ((intCoord x i - intCoord y i) + (intCoord y i - intCoord z i)).natAbs := by
      congr 1
      omega
    _ ≤ (intCoord x i - intCoord y i).natAbs +
        (intCoord y i - intCoord z i).natAbs := Int.natAbs_add_le _ _
    _ ≤ dist x y + dist y z := Nat.add_le_add
      ((dist_le_iff _ _ _).1 le_rfl i) ((dist_le_iff _ _ _).1 le_rfl i)

theorem dist_translate (r x y : Vertex) :
    dist (translate r x) (translate r y) = dist x y := by
  unfold Routes.dist
  apply Finset.sup_congr rfl
  intro i hi
  change ((intCoord r i + intCoord x i) - (intCoord r i + intCoord y i)).natAbs =
    (intCoord x i - intCoord y i).natAbs
  rw [add_sub_add_left_eq_sub]

theorem perturb_step (n s : ℕ) (hs : s < n) (ω : Noise) (j : Fin 2) :
    |perturb n ω j (s+1) - perturb n ω j s| ≤ (1 : ℤ) := by
  have ht : s+1 ≤ n := by omega
  have hfold := OAI.HardSphere.DyadicSkeleton.fold_time_lipschitz n (s+1) s ht (by omega)
  have hpos := OAI.HardSphere.DyadicSkeleton.position_lipschitz ω j
    (min (s+1) (n-(s+1))) (min s (n-s))
  change |position ω j _ - position ω j _| ≤ _ at hpos
  have htone : |((s+1:ℕ):ℝ)-(s:ℝ)| = 1 := by simp
  rw [htone] at hfold
  have hd : |position ω j (min (s+1) (n-(s+1))) / 8 -
      position ω j (min s (n-s)) / 8| ≤ 1/16 := by
    rw [← sub_div, abs_div]
    norm_num
    linarith
  have h1 := Int.floor_le (position ω j (min (s+1) (n-(s+1))) / 8)
  have h2 := Int.lt_floor_add_one (position ω j (min (s+1) (n-(s+1))) / 8)
  have h3 := Int.floor_le (position ω j (min s (n-s)) / 8)
  have h4 := Int.lt_floor_add_one (position ω j (min s (n-s)) / 8)
  unfold perturb
  apply abs_le.mpr
  constructor <;> by_contra hn
  · have hh : (2:ℝ) ≤ (⌊position ω j (min s (n-s)) / 8⌋:ℝ) -
        (⌊position ω j (min (s+1) (n-(s+1))) / 8⌋:ℝ) := by exact_mod_cast (by omega :
          2 ≤ ⌊position ω j (min s (n-s)) / 8⌋ -
          ⌊position ω j (min (s+1) (n-(s+1))) / 8⌋)
    have := (abs_le.mp hd).1
    linarith
  · have hh : (2:ℝ) ≤ (⌊position ω j (min (s+1) (n-(s+1))) / 8⌋:ℝ) -
        (⌊position ω j (min s (n-s)) / 8⌋:ℝ) := by exact_mod_cast (by omega :
          2 ≤ ⌊position ω j (min (s+1) (n-(s+1))) / 8⌋ -
          ⌊position ω j (min s (n-s)) / 8⌋)
    have := (abs_le.mp hd).2
    linarith

theorem areaBase_step (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ)
    (hs : s < H/64) : dist (areaBase H ω b (s+1)) (areaBase H ω b s) ≤ 3 := by
  have hd := abs_le.mp (perturb_step (H/64) s hs (ω.2 b) 0)
  have he := abs_le.mp (perturb_step (H/64) s hs (ω.2 b) 1)
  apply (dist_le_iff _ _ _).2
  intro i
  have h : |intCoord (areaBase H ω b (s+1)) i - intCoord (areaBase H ω b s) i| ≤ (3:ℤ) := by
    fin_cases b <;> fin_cases i <;> simp [areaBase, intCoord_ofInt, abs_le] at * <;> omega
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem sign_progress (d : ℤ) (k : ℕ) (hk : k < d.natAbs) :
    min 0 d ≤ Int.sign d * ((k:ℤ)+1) ∧ Int.sign d * ((k:ℤ)+1) ≤ max 0 d := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · simp only [Int.sign_eq_neg_one_of_neg hd, neg_one_mul,
      min_eq_right (le_of_lt hd), max_eq_left (le_of_lt hd)]
    have h := Int.natCast_natAbs d
    rw [abs_of_neg hd] at h
    omega
  · simp_all
  · simp only [Int.sign_eq_one_of_pos hd, one_mul,
      min_eq_left (le_of_lt hd), max_eq_right (le_of_lt hd)]
    have h := Int.natCast_natAbs d
    rw [abs_of_pos hd] at h
    omega

theorem axisTail_box (x y v : Vertex) (i : Fin 3)
    (hv : ∀ j, min (intCoord x j) (intCoord y j) ≤ intCoord v j ∧
      intCoord v j ≤ max (intCoord x j) (intCoord y j))
    (z : Vertex) (hz : z ∈ axisTail v i (intCoord y i-intCoord v i)) :
    ∀ j, min (intCoord x j) (intCoord y j) ≤ intCoord z j ∧
      intCoord z j ≤ max (intCoord x j) (intCoord y j) := by
  simp only [axisTail, List.mem_map] at hz
  obtain ⟨k,hk,rfl⟩ := hz
  change k ∈ (List.range (intCoord y i-intCoord v i).natAbs).flatMap
    (fun a : ℕ => [(a : ℤ)]) at hk
  simp only [List.mem_flatMap, List.mem_singleton, List.mem_range] at hk
  obtain ⟨a,ha,rfl⟩ := hk
  have hp := sign_progress _ a ha
  intro j
  by_cases hj : j = i
  · subst j
    simp only [intCoord_ofInt, ite_eq_left]
    have hvi := hv i
    omega
  · simpa [intCoord_ofInt, hj] using hv j

theorem refine_length_le (x y : Vertex) (r : ℕ) (hxy : dist y x ≤ r) :
    (refine x y).length ≤ 1+3*r := by
  have h0 := (dist_le_iff _ _ _).1 hxy 0
  have h1 := (dist_le_iff _ _ _).1 hxy 1
  have h2 := (dist_le_iff _ _ _).1 hxy 2
  simp [refine, axisTail]
  omega

theorem refine_box (x y z : Vertex) (hz : z ∈ refine x y) :
    ∀ j, min (intCoord x j) (intCoord y j) ≤ intCoord z j ∧
      intCoord z j ≤ max (intCoord x j) (intCoord y j) := by
  have hx : ∀ j, min (intCoord x j) (intCoord y j) ≤ intCoord x j ∧
      intCoord x j ≤ max (intCoord x j) (intCoord y j) :=
    fun j => ⟨min_le_left _ _, le_max_left _ _⟩
  have ha : ∀ j, min (intCoord x j) (intCoord y j) ≤
      intCoord (ofInt ![intCoord y 0,intCoord x 1,intCoord x 2]) j ∧
      intCoord (ofInt ![intCoord y 0,intCoord x 1,intCoord x 2]) j ≤
        max (intCoord x j) (intCoord y j) := by
    intro j
    fin_cases j <;> simp [intCoord_ofInt]
  have hb : ∀ j, min (intCoord x j) (intCoord y j) ≤
      intCoord (ofInt ![intCoord y 0,intCoord y 1,intCoord x 2]) j ∧
      intCoord (ofInt ![intCoord y 0,intCoord y 1,intCoord x 2]) j ≤
        max (intCoord x j) (intCoord y j) := by
    intro j
    fin_cases j <;> simp [intCoord_ofInt]
  simp only [refine, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | hz) | hz) | hz
  · exact hx
  · exact axisTail_box x y x 0 hx z hz
  · exact axisTail_box x y _ 1 ha z hz
  · exact axisTail_box x y _ 2 hb z hz

theorem refine_dist_start (x y z : Vertex) (r : ℕ) (hxy : dist y x ≤ r)
    (hz : z ∈ refine x y) : dist z x ≤ r := by
  apply (dist_le_iff _ _ _).2
  intro i
  have hb := refine_box x y z hz i
  have hy := (dist_le_iff _ _ _).1 hxy i
  have hy' : |intCoord y i-intCoord x i| ≤ (r:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hy
  have hy'' := abs_le.mp hy'
  have hz' : |intCoord z i-intCoord x i| ≤ (r:ℤ) := abs_le.mpr (by omega)
  rw [← Int.natCast_natAbs] at hz'
  exact_mod_cast hz'

end SFLean.Full.W.RTW065

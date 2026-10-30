module

public import SFLean.W.RTW079.Lattice
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem perturb_bounds (n : ℕ) (hn : 1 ≤ n) (ω : Noise) (j : Fin 2) (s : ℕ) :
    -(n : ℤ) ≤ perturb n ω j s ∧ perturb n ω j s ≤ n := by
  have hp := OAI.HardSphere.DyadicSkeleton.position_abs_le ω j (min s (n-s))
  change |position ω j (min s (n-s))| ≤ ((min s (n-s) : ℕ) : ℝ)/2 at hp
  have ht : ((min s (n-s) : ℕ) : ℝ) ≤ n := by exact_mod_cast (min_le_right s (n-s)).trans (Nat.sub_le n s)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo := Int.lt_floor_add_one (position ω j (min s (n-s)) / 8)
  have hhi := Int.floor_le (position ω j (min s (n-s)) / 8)
  obtain ⟨hp₁, hp₂⟩ := abs_le.1 hp
  unfold perturb
  constructor
  · have : -(n : ℝ) < (⌊position ω j (min s (n-s)) / 8⌋ : ℝ) + 1 := by linarith
    exact_mod_cast (show -(n : ℝ) ≤ ⌊position ω j (min s (n-s)) / 8⌋ by
      by_contra h
      have h' : ⌊position ω j (min s (n-s)) / 8⌋ ≤ -(n : ℤ)-1 := by
        have : ⌊position ω j (min s (n-s)) / 8⌋ < -(n : ℤ) := by exact_mod_cast (lt_of_not_ge h)
        omega
      have : (⌊position ω j (min s (n-s)) / 8⌋ : ℝ) ≤ -(n : ℝ)-1 := by exact_mod_cast h'
      linarith)
  · exact_mod_cast (show (⌊position ω j (min s (n-s)) / 8⌋ : ℝ) ≤ n by linarith)

theorem areaBase_bounds (H : ℕ) (hn : 1 ≤ H/64) (ω : AreaSeed H) (b : Fin 4)
    (s : ℕ) (hs : s ≤ H/64) (i : Fin 3) :
    -3*(H/64 : ℕ) ≤ intCoord (areaBase H ω b s) i ∧
      intCoord (areaBase H ω b s) i ≤ 3*(H/64 : ℕ) := by
  have hd := perturb_bounds (H/64) hn (ω.2 b) 0 s
  have he := perturb_bounds (H/64) hn (ω.2 b) 1 s
  have hs' : (s : ℤ) ≤ (H/64 : ℕ) := by exact_mod_cast hs
  unfold areaBase
  split_ifs <;> fin_cases i <;> norm_num [intCoord, ofInt] <;> omega

theorem axisTail_bounds (x : Vertex) (i : Fin 3) (d L U : ℤ)
    (hx : ∀ j, L ≤ intCoord x j ∧ intCoord x j ≤ U)
    (ht : L ≤ intCoord x i + d ∧ intCoord x i + d ≤ U)
    {z : Vertex} (hz : z ∈ axisTail x i d) (j : Fin 3) :
    L ≤ intCoord z j ∧ intCoord z j ≤ U := by
  simp [axisTail, List.mem_flatten] at hz
  obtain ⟨l, hk', rfl⟩ := hz
  change L ≤ intCoord x j + (if j = i then Int.sign d * ((l : ℤ)+1) else 0) ∧
    intCoord x j + (if j = i then Int.sign d * ((l : ℤ)+1) else 0) ≤ U
  by_cases hji : j = i
  · subst j
    simp only [ite_true]
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · rw [Int.sign_eq_neg_one_of_neg hd]
      have habs : (d.natAbs : ℤ) = -d := by rw [Int.natCast_natAbs, abs_of_neg hd]
      have hk'' : (l : ℤ) < d.natAbs := by exact_mod_cast hk'
      have := hx i
      omega
    · simp at hk'
    · rw [Int.sign_eq_one_of_pos hd]
      have habs : (d.natAbs : ℤ) = d := by rw [Int.natCast_natAbs, abs_of_pos hd]
      have hk'' : (l : ℤ) < d.natAbs := by exact_mod_cast hk'
      have := hx i
      omega
  · simpa only [if_neg hji, add_zero] using hx j

theorem refine_bounds (a b : Vertex) (L U : ℤ)
    (ha : ∀ i, L ≤ intCoord a i ∧ intCoord a i ≤ U)
    (hb : ∀ i, L ≤ intCoord b i ∧ intCoord b i ≤ U)
    {z : Vertex} (hz : z ∈ refine a b) (i : Fin 3) :
    L ≤ intCoord z i ∧ intCoord z i ≤ U := by
  let c := ofInt ![intCoord b 0, intCoord a 1, intCoord a 2]
  let d := ofInt ![intCoord b 0, intCoord b 1, intCoord a 2]
  have hc : ∀ j, L ≤ intCoord c j ∧ intCoord c j ≤ U := by
    intro j; fin_cases j <;> first | exact ha _ | exact hb _
  have hd : ∀ j, L ≤ intCoord d j ∧ intCoord d j ≤ U := by
    intro j; fin_cases j <;> first | exact ha _ | exact hb _
  simp only [refine, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((rfl | hz) | hz) | hz
  · exact ha i
  · apply axisTail_bounds a 0 _ L U ha _ hz i
    have := hb 0
    omega
  · apply axisTail_bounds c 1 _ L U hc _ hz i
    change L ≤ intCoord a 1 + (intCoord b 1-intCoord a 1) ∧
      intCoord a 1 + (intCoord b 1-intCoord a 1) ≤ U
    have := hb 1
    omega
  · apply axisTail_bounds d 2 _ L U hd _ hz i
    change L ≤ intCoord a 2 + (intCoord b 2-intCoord a 2) ∧
      intCoord a 2 + (intCoord b 2-intCoord a 2) ≤ U
    have := hb 2
    omega

theorem segment_bounds (n : ℕ) (f : ℕ → Vertex) (L U : ℤ)
    (hf : ∀ s ≤ n, ∀ i, L ≤ intCoord (f s) i ∧ intCoord (f s) i ≤ U)
    {z : Vertex} (hz : z ∈ segment n f) (i : Fin 3) :
    L ≤ intCoord z i ∧ intCoord z i ≤ U := by
  simp only [SFLean.Full.Routes.segment, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at hz
  rcases hz with ⟨s, hs, hz⟩ | rfl
  · exact refine_bounds _ _ L U (hf s (by omega)) (hf (s+1) (by omega))
      (List.mem_of_mem_dropLast hz) i
  · exact hf n le_rfl i

theorem polygon_bounds (H : ℕ) (hn : 1 ≤ H/64) (x : Vertex) (ω : AreaSeed H)
    {z : Vertex} (hz : z ∈ polygon H x ω) (i : Fin 3) :
    intCoord x i + ((H+2)/3 : ℕ) - 3*(H/64 : ℕ) ≤ intCoord z i ∧
      intCoord z i ≤ intCoord x i + (H/2 : ℕ) + 3*(H/64 : ℕ) := by
  obtain ⟨b, _, hz⟩ := List.mem_flatMap.1 hz
  have hz' := List.mem_of_mem_dropLast hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz'
  have hab := segment_bounds (H/64) (areaBase H ω b) _ _
    (fun s hs j => areaBase_bounds H hn ω b s hs j) ha i
  have hroot := (ω.1 i).isLt
  change (ω.1 i).val < H/2-(H+2)/3+1 at hroot
  change intCoord x i + ((H+2)/3 : ℕ) - 3*(H/64 : ℕ) ≤
      intCoord x i + ((H+2)/3 : ℕ) + ((ω.1 i).val : ℤ) + intCoord a i ∧
    intCoord x i + ((H+2)/3 : ℕ) + ((ω.1 i).val : ℤ) + intCoord a i ≤
      intCoord x i + (H/2 : ℕ) + 3*(H/64 : ℕ)
  have hdiv : (H+2)/3 ≤ H/2 := by omega
  omega

theorem polygon_near_cube (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (ω : AreaSeed H) :
    near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ⊆ cube H x := by
  have hn : 1 ≤ H/64 := by omega
  intro z hz i
  obtain ⟨a, ha, hza⟩ := hz
  have hcoord := (dist_le_iff z a _).1 hza i
  have hb := polygon_bounds H hn x ω ha i
  have hr := Nat.sqrt_le_self (H/64)
  have habs : |intCoord z i - intCoord a i| ≤ (Nat.sqrt (H/64)+1 : ℕ) := by
    simpa only [Int.natCast_natAbs] using
      (show ((intCoord z i - intCoord a i).natAbs : ℤ) ≤ (Nat.sqrt (H/64)+1 : ℕ) by
        exact_mod_cast hcoord)
  obtain ⟨hlo, hhi⟩ := abs_le.1 habs
  change intCoord x i ≤ intCoord z i ∧ intCoord z i < intCoord x i + (H : ℕ)
  omega

end SFLean.Full.W.RTW079

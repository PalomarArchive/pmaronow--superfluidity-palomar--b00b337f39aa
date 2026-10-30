module

public import SFLean.W.RTW052.Transverse
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW052

lemma folded_dist_le_one (n s : ℕ) :
    Nat.dist (min (s+1) (n-(s+1))) (min s (n-s)) ≤ 1 := by
  simp only [Nat.dist, min_def]
  split_ifs <;> omega

lemma folded_position_step (n s : ℕ) (ω : Noise) (j : Fin 2) :
    |position ω j (min (s+1) (n-(s+1))) - position ω j (min s (n-s))| ≤ 1 := by
  have h := (velocityBounds_proved.2.2 ω j 0).2.2
    (min (s+1) (n-(s+1))) (min s (n-s))
  have hd : (Nat.dist (min (s+1) (n-(s+1))) (min s (n-s)) : ℝ) ≤ 1 :=
    by exact_mod_cast folded_dist_le_one n s
  linarith

lemma floor_step_bound {a b : ℝ} (h : |a-b| ≤ 1) :
    (⌊a⌋ - ⌊b⌋).natAbs ≤ 2 := by
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  have hlo : (-2 : ℝ) ≤ ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hhi : (((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)) ≤ 2 := by push_cast; linarith
  have hlo' : (-2 : ℤ) ≤ ⌊a⌋ - ⌊b⌋ := by exact_mod_cast hlo
  have hhi' : ⌊a⌋ - ⌊b⌋ ≤ (2 : ℤ) := by exact_mod_cast hhi
  omega

lemma winding_floor_step (K s : ℕ) (ω : WindingSeed K) (j : Fin 2) :
    (⌊position ω.2 j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω.2 j (min s (K-s))⌋).natAbs ≤ 2 :=
  floor_step_bound (folded_position_step K s ω.2 j)

lemma perturb_step (n s : ℕ) (ω : Noise) (j : Fin 2) :
    (perturb n ω j (s+1) - perturb n ω j s).natAbs ≤ 2 := by
  apply floor_step_bound
  have h := folded_position_step n s ω j
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

lemma refine_length (x y : Vertex) : (refine x y).length =
    1 + (intCoord y 0-intCoord x 0).natAbs +
      (intCoord y 1-intCoord x 1).natAbs + (intCoord y 2-intCoord x 2).natAbs := by
  simp [refine, axisTail, intCoord, ofInt]
  omega

lemma refine_first_endpoints (x y z : Vertex)
    (hd : intCoord y 0 - intCoord x 0 = 1 ∨ intCoord y 0 - intCoord x 0 = -1)
    (hz : z ∈ refine x y) : intCoord z 0 = intCoord x 0 ∨ intCoord z 0 = intCoord y 0 := by
  have hlen : (intCoord y 0 - intCoord x 0).natAbs = 1 := by rcases hd with h | h <;> simp [h]
  simp only [refine, List.mem_append, List.mem_singleton, or_assoc] at hz
  rcases hz with rfl | hz | hz | hz
  · exact Or.inl rfl
  · simp only [axisTail, List.mem_map] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    have hk0 : k = 0 := by
      simpa [hlen] using hk
    subst k
    right
    change intCoord x 0 + Int.sign (intCoord y 0 - intCoord x 0) * (0+1) = intCoord y 0
    rcases hd with h | h
    · rw [h]
      norm_num
      omega
    · rw [h]
      norm_num
      omega
  · simp only [axisTail, List.mem_map] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    right
    change intCoord y 0 + 0 = intCoord y 0
    omega
  · simp only [axisTail, List.mem_map] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    right
    change intCoord y 0 + 0 = intCoord y 0
    omega

lemma sum_map_dropLast_le {α : Type*} (P : List α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((P.dropLast).map f).sum ≤ (P.map f).sum := by
  apply ((List.dropLast_sublist P).map f).sum_le_sum
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  exact hf z

lemma refine_weight_le (x y : Vertex) (f : ℤ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hd : intCoord y 0 - intCoord x 0 = 1 ∨ intCoord y 0 - intCoord x 0 = -1)
    (hlen : (refine x y).length ≤ 8) :
    ((refine x y).map fun z => f (intCoord z 0)).sum ≤
      8 * (f (intCoord x 0) + f (intCoord y 0)) := by
  have h : ∀ v ∈ (refine x y).map (fun z => f (intCoord z 0)),
      v ≤ f (intCoord x 0) + f (intCoord y 0) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    rcases refine_first_endpoints x y z hd hz with h | h
    · rw [h]
      exact le_add_of_nonneg_right (hf _)
    · rw [h]
      exact le_add_of_nonneg_left (hf _)
  calc
    _ ≤ ((refine x y).length : ℝ) * (f (intCoord x 0) + f (intCoord y 0)) := by
      simpa only [nsmul_eq_mul, List.length_map] using List.sum_le_length_nsmul _ _ h
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (add_nonneg (hf _) (hf _))

lemma winding_refine_length (K s : ℕ) (ω : WindingSeed K) :
    (refine (windingBase K ω s) (windingBase K ω (s+1))).length ≤ 8 := by
  have h0 := winding_floor_step K s ω 0
  have h1 := winding_floor_step K s ω 1
  rw [refine_length]
  simp [windingBase, intCoord, ofInt] at *
  omega

lemma area_base_first (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ) :
    intCoord (areaBase H ω b s) 0 =
      if b = 0 then (s : ℤ) else if b = 1 then (H/64 : ℕ) + (s : ℤ)
      else if b = 2 then 2*(H/64 : ℕ) - (s : ℤ) else (H/64 : ℕ) - (s : ℤ) := by
  fin_cases b <;> simp [areaBase, intCoord, ofInt]

lemma area_refine_length (H s : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    (refine (areaBase H ω b s) (areaBase H ω b (s+1))).length ≤ 8 := by
  have h0 := perturb_step (H/64) s (ω.2 b) 0
  have h1 := perturb_step (H/64) s (ω.2 b) 1
  rw [refine_length]
  fin_cases b <;> simp [areaBase, intCoord, ofInt] at * <;> omega

lemma area_first_step (H s : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    intCoord (areaBase H ω b (s+1)) 0 - intCoord (areaBase H ω b s) 0 = 1 ∨
    intCoord (areaBase H ω b (s+1)) 0 - intCoord (areaBase H ω b s) 0 = -1 := by
  fin_cases b <;> simp [area_base_first]

lemma sum_map_flatMap {α β : Type*} (P : List α) (g : α → List β) (f : β → ℝ) :
    ((P.flatMap g).map f).sum = (P.map fun x => ((g x).map f).sum).sum := by
  induction P with
  | nil => simp
  | cons x P ih => simp [List.flatMap_cons, ih]

lemma sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ s ∈ Finset.range n, f s := by
  have h : (List.range n).toFinset = Finset.range n := by ext i; simp
  rw [← h]
  exact (List.sum_toFinset f (List.nodup_range (n := n))).symm

lemma segment_weight_le (n : ℕ) (b : ℕ → Vertex) (f : ℤ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (M : ℝ)
    (hd : ∀ s < n, intCoord (b (s+1)) 0 - intCoord (b s) 0 = 1 ∨
      intCoord (b (s+1)) 0 - intCoord (b s) 0 = -1)
    (hlen : ∀ s < n, (refine (b s) (b (s+1))).length ≤ 8)
    (h0 : (∑ s ∈ Finset.range n, f (intCoord (b s) 0)) ≤ M)
    (h1 : (∑ s ∈ Finset.range n, f (intCoord (b (s+1)) 0)) ≤ M)
    (he : f (intCoord (b n) 0) ≤ M) :
    ((segment n b).map fun z => f (intCoord z 0)).sum ≤ 17*M := by
  have hs (s : ℕ) (hs : s < n) :
      (((refine (b s) (b (s+1))).dropLast).map fun z => f (intCoord z 0)).sum ≤
      8 * (f (intCoord (b s) 0) + f (intCoord (b (s+1)) 0)) :=
    (sum_map_dropLast_le _ _ (fun _ => hf _)).trans
      (refine_weight_le _ _ f hf (hd s hs) (hlen s hs))
  rw [Routes.segment, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    sum_map_flatMap, sum_map_range]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun s hs' => hs s (Finset.mem_range.mp hs'))
  have heq : (∑ s ∈ Finset.range n,
      8 * (f (intCoord (b s) 0) + f (intCoord (b (s+1)) 0))) =
      8 * ((∑ s ∈ Finset.range n, f (intCoord (b s) 0)) +
        ∑ s ∈ Finset.range n, f (intCoord (b (s+1)) 0)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [heq] at hsum
  linarith

end SFLean.Full.W.RTW052

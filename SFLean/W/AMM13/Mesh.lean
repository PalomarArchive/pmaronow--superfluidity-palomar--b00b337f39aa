module

public import SFLean.W.AMM13.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

def firstIndex (q : Parameters) (i : Fin (halfMesh q)) : Fin (meshCount q) :=
  ⟨i.val, by dsimp [meshCount]; omega⟩

def lastIndex (q : Parameters) (i : Fin (halfMesh q)) : Fin (meshCount q) :=
  ⟨halfMesh q + i.rev.val, by dsimp [meshCount]; omega⟩

theorem mesh_time_ranges (m : ℕ) (i : Fin m) :
    (i:ℝ)/m ∈ Icc (0:ℝ) 1 ∧ ((i:ℝ)+1)/m ∈ Icc (0:ℝ) 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast i.pos
  have hi : (i:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  constructor <;> constructor
  · positivity
  · exact (div_le_one hm).mpr (by linarith)
  · positivity
  · exact (div_le_one hm).mpr hi

theorem halfOscillation_left (q : Parameters) (i : Fin (halfMesh q)) (w : SinglePath) :
    halfOscillation q i (left w) = meshOscillation q (firstIndex q i) w := by
  obtain ⟨ha, hb⟩ := mesh_time_ranges (halfMesh q) i
  unfold halfOscillation meshOscillation
  rw [diameterOn_left w ha hb]
  congr 2 <;> dsimp [meshCount, firstIndex] <;> push_cast <;> ring

theorem halfOscillation_right (q : Parameters) (i : Fin (halfMesh q)) (w : SinglePath) :
    halfOscillation q i (right w) = meshOscillation q (lastIndex q i) w := by
  obtain ⟨ha, hb⟩ := mesh_time_ranges (halfMesh q) i
  have hm : (0:ℝ) < halfMesh q := by exact_mod_cast i.pos
  have hi : ((i.rev.val : ℕ) : ℝ) = (halfMesh q : ℝ)-1-i := by
    have he : i.rev.val + 1 + i.val = halfMesh q := by rw [Fin.val_rev]; omega
    have he' : ((i.rev.val : ℕ) : ℝ) + 1 + (i:ℝ) = halfMesh q := by exact_mod_cast he
    linarith
  unfold halfOscillation meshOscillation
  rw [diameterOn_right w ha hb, diameterOn_swap]
  congr 2
  · change 1 - ((i:ℝ)+1)/(halfMesh q:ℝ)/2 =
      ((halfMesh q + i.rev.val:ℕ):ℝ)/((2*halfMesh q:ℕ):ℝ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hi]
    field_simp [hm.ne']
    <;> ring
  · change 1 - (i:ℝ)/(halfMesh q:ℝ)/2 =
      (((halfMesh q + i.rev.val:ℕ):ℝ)+1)/((2*halfMesh q:ℕ):ℝ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hi]
    field_simp [hm.ne']
    <;> ring

theorem sum_mesh_halves (q : Parameters) (f : Fin (meshCount q) → ℝ) :
    ∑ i, f i = (∑ i, f (firstIndex q i)) + ∑ i, f (lastIndex q i) := by
  have e : halfMesh q + halfMesh q = meshCount q := by simp [meshCount, two_mul]
  calc
    _ = ∑ i : Fin (halfMesh q + halfMesh q), f (i.cast e) := (Fin.sum_congr' f e).symm
    _ = (∑ i, f (firstIndex q i)) +
        ∑ i : Fin (halfMesh q), f (⟨halfMesh q+i.val, by dsimp [meshCount]; omega⟩) := by
      rw [Fin.sum_univ_add]
      rfl
    _ = _ := by
      congr 1
      simpa only [lastIndex, Fin.revPerm_apply] using
        (Equiv.sum_comp (Fin.revPerm (n := halfMesh q))
          (fun i : Fin (halfMesh q) => f ⟨halfMesh q+i.val, by dsimp [meshCount]; omega⟩)).symm

theorem mean_mesh_halves (q : Parameters) (w : SinglePath) :
    (meshCount q : ℝ)⁻¹ * ∑ j, (1+meshOscillation q j w)^3 =
      (halfMean q (left w)+halfMean q (right w))/2 := by
  rw [sum_mesh_halves]
  simp_rw [← halfOscillation_left q _ w, ← halfOscillation_right q _ w]
  dsimp [halfMean, meshCount]
  push_cast
  ring

theorem half_windows (q : Parameters) (w : SinglePath)
    (ht : 0 < q.t) (hD : 0 < density q) (hscale : (density q)⁻¹ < q.t) :
    diameterOn 0 ((density q)⁻¹/q.t) (left w) =
        diameterOn 0 ((density q)⁻¹/delta q) w ∧
      diameterOn 0 ((density q)⁻¹/q.t) (right w) =
        diameterOn (1-(density q)⁻¹/delta q) 1 w := by
  have hw : (density q)⁻¹/q.t ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one ht).mpr hscale.le⟩
  have he : (density q)⁻¹/q.t/2 = (density q)⁻¹/delta q := by unfold delta; ring
  constructor
  · rw [diameterOn_left w (by norm_num) hw, zero_div, he]
  · rw [diameterOn_right w (by norm_num) hw, zero_div, sub_zero, he, diameterOn_swap]

theorem mesh_index_halves (q : Parameters) (i : Fin (meshCount q)) :
    (∃ j, firstIndex q j = i) ∨ ∃ j, lastIndex q j = i := by
  by_cases hi : i.val < halfMesh q
  · exact Or.inl ⟨⟨i.val, hi⟩, by apply Fin.ext; rfl⟩
  · let j : Fin (halfMesh q) := ⟨i.val-halfMesh q, by have := i.isLt; dsimp [meshCount] at *; omega⟩
    refine Or.inr ⟨j.rev, ?_⟩
    apply Fin.ext
    simp only [lastIndex, Fin.rev_rev]
    dsimp [j]
    omega

theorem irregular_half_union (s : Spatial) (q : Parameters) (w : SinglePath)
    (ht : 0 < q.t) (hD : 0 < density q) (hs : (density q)⁻¹ < q.t) :
    ¬regular s q w → left w ∈ halfBad s q ∨ right w ∈ halfBad s q := by
  intro h
  by_contra hn
  obtain ⟨hl, hr⟩ : halfGood s q (left w) ∧ halfGood s q (right w) := by
    simpa only [halfBad, mem_setOf_eq, not_or, not_not] using hn
  obtain ⟨hwl, hwr⟩ := half_windows q w ht hD hs
  apply h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rcases mesh_index_halves q i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa only [halfOscillation_left] using hl.1 j
    · simpa only [halfOscillation_right] using hr.1 j
  · rw [mean_mesh_halves]
    linarith [hl.2.1, hr.2.1]
  · rw [← hwl]
    exact hl.2.2
  · rw [← hwr]
    exact hr.2.2

theorem two_bad_halves_irregular (s : Spatial) (q : Parameters) (w : SinglePath)
    (ht : 0 < q.t) (hD : 0 < density q) (hs : (density q)⁻¹ < q.t) :
    left w ∈ halfBad s q ∧ right w ∈ halfBad s q → ¬regular s q w := by
  rintro ⟨hl, hr⟩ hreg
  obtain ⟨hwl, hwr⟩ := half_windows q w ht hD hs
  have hmaxl : ∀ j, halfOscillation q j (left w) ≤ density q^(1/12 : ℝ) := by
    intro j
    simpa only [halfOscillation_left] using hreg.1 (firstIndex q j)
  have hmaxr : ∀ j, halfOscillation q j (right w) ≤ density q^(1/12 : ℝ) := by
    intro j
    simpa only [halfOscillation_right] using hreg.1 (lastIndex q j)
  have hml : s.Creg < halfMean q (left w) := lt_of_not_ge fun hmean =>
    hl ⟨hmaxl, hmean, hwl.trans_le hreg.2.2.1⟩
  have hmr : s.Creg < halfMean q (right w) := lt_of_not_ge fun hmean =>
    hr ⟨hmaxr, hmean, hwr.trans_le hreg.2.2.2⟩
  have hm := hreg.2.1
  rw [mean_mesh_halves] at hm
  linarith

end SFLean.Full.W.AMM13

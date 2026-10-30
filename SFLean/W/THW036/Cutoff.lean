module

public import SFLean.Full.Thermal.Energy.Insertion

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW036

open SFLean.Full.Thermal.Energy

theorem insertionCutoff_nonneg (r d : ℝ) : 0 ≤ insertionCutoff r d :=
  le_max_left _ _

theorem insertionCutoff_le_one (r d : ℝ) : insertionCutoff r d ≤ 1 := by
  exact max_le (by norm_num) (min_le_left _ _)

theorem insertionCutoff_eq_zero {r d : ℝ} (hr : 0 < r) (hd : d ≤ 11*r/10) :
    insertionCutoff r d = 0 := by
  apply max_eq_left
  apply (min_le_right _ _).trans
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (by positivity)

theorem insertionCutoff_eq_one {r d : ℝ} (hr : 0 < r) (hd : 2*r ≤ d) :
    insertionCutoff r d = 1 := by
  have hden : 0 < 9*r/10 := by positivity
  have h : 1 ≤ (d - 11*r/10) / (9*r/10) := by
    rw [le_div_iff₀ hden]
    linarith
  simp [insertionCutoff, min_eq_left h]

theorem continuous_insertionCutoff (r : ℝ) : Continuous (insertionCutoff r) := by
  unfold insertionCutoff
  fun_prop

def minimumCutoff {j : ℕ} (g : Geometry) (r : ℝ) (X : Config j) (y : Point) : ℝ :=
  sInf (insert 1 (Set.range (fun i : Fin j => insertionCutoff r (distance g y (X i)))))

theorem minimumCutoff_nonneg {j : ℕ} (g : Geometry) (r : ℝ)
    (X : Config j) (y : Point) : 0 ≤ minimumCutoff g r X y := by
  apply le_csInf (insert_nonempty _ _)
  rintro d (hd | ⟨i, rfl⟩)
  · subst d
    norm_num
  · exact insertionCutoff_nonneg _ _

theorem minimumCutoff_le_one {j : ℕ} (g : Geometry) (r : ℝ)
    (X : Config j) (y : Point) : minimumCutoff g r X y ≤ 1 := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d (hd | ⟨i, rfl⟩)
    · subst d
      norm_num
    · exact insertionCutoff_nonneg _ _
  · exact mem_insert _ _

theorem minimumCutoff_le {j : ℕ} (g : Geometry) (r : ℝ)
    (X : Config j) (y : Point) (i : Fin j) :
    minimumCutoff g r X y ≤ insertionCutoff r (distance g y (X i)) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d (hd | ⟨k, rfl⟩)
    · subst d
      norm_num
    · exact insertionCutoff_nonneg _ _
  · exact mem_insert_of_mem _ (mem_range_self i)

theorem minimumCutoff_eq_zero {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (X : Config j) (y : Point) (i : Fin j)
    (hd : distance g y (X i) ≤ 11*r/10) : minimumCutoff g r X y = 0 := by
  apply le_antisymm _ (minimumCutoff_nonneg g r X y)
  exact (minimumCutoff_le g r X y i).trans_eq (insertionCutoff_eq_zero hr hd)

theorem rawOrbital_eq_mul_minimumCutoff {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (X : Config j) (y : Point) :
    rawOrbital g r w X y = w.value y * minimumCutoff g r X y := rfl

theorem rawOrbital_sq_le {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (X : Config j) (y : Point) :
    rawOrbital g r w X y ^ 2 ≤ w.value y ^ 2 := by
  rw [rawOrbital_eq_mul_minimumCutoff, mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  nlinarith [minimumCutoff_nonneg g r X y, minimumCutoff_le_one g r X y]

theorem rawOrbital_eq_zero_of_near {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (X : Config j) (y : Point) (i : Fin j)
    (hd : distance g y (X i) ≤ 11*r/10) : rawOrbital g r w X y = 0 := by
  rw [rawOrbital_eq_mul_minimumCutoff, minimumCutoff_eq_zero hr X y i hd, mul_zero]

theorem normalizedOrbital_eq_zero_of_near {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (X : Config j) (y : Point) (i : Fin j)
    (hd : distance g y (X i) ≤ 11*r/10) : normalizedOrbital g r w X y = 0 := by
  rw [normalizedOrbital, rawOrbital_eq_zero_of_near hr w X y i hd, zero_div]

theorem normalizedOrbital_denominator_pos {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (X : Config j) :
    0 < max (Real.sqrt (fiberMass g r w X)) (1/2) := by
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem normalizedOrbital_sq_le {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (X : Config j) (y : Point) :
    normalizedOrbital g r w X y ^ 2 ≤ 4 * w.value y ^ 2 := by
  have h := normalizedOrbital_denominator_pos g r w X
  have hhalf : (1/2 : ℝ) ≤ max (Real.sqrt (fiberMass g r w X)) (1/2) :=
    le_max_right _ _
  rw [normalizedOrbital, div_pow, div_le_iff₀ (sq_pos_of_pos h)]
  have hs : (1/4 : ℝ) ≤ (max (Real.sqrt (fiberMass g r w X)) (1/2)) ^ 2 := by
    nlinarith
  nlinarith [rawOrbital_sq_le g r w X y, sq_nonneg (w.value y)]

theorem continuous_distance (g : Geometry) :
    Continuous (fun p : Point × Point => distance g p.1 p.2) := by
  cases g with
  | container U =>
    change Continuous (fun p : Point × Point => Real.sqrt (∑ c, (p.1 c - p.2 c) ^ 2))
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ (fun c _ =>
      (((continuous_apply c).comp continuous_fst).sub
        ((continuous_apply c).comp continuous_snd)).pow 2))
  | torus L =>
    change Continuous (fun p : Point × Point => Real.sqrt
      (∑ c : Fin 3, dist (p.1 c : AddCircle L.val) (p.2 c : AddCircle L.val) ^ 2))
    apply Real.continuous_sqrt.comp
    apply continuous_finsetSum
    intro c _
    exact (((AddCircle.continuous_mk' L.val).comp
      ((continuous_apply c).comp continuous_fst)).dist
        ((AddCircle.continuous_mk' L.val).comp
          ((continuous_apply c).comp continuous_snd))).pow 2

theorem minimumCutoff_eq_inf' {j : ℕ} (g : Geometry) (r : ℝ)
    (X : Config j) (y : Point) :
    minimumCutoff g r X y = (Finset.univ : Finset (Option (Fin j))).inf'
      Finset.univ_nonempty
        (fun i => i.elim 1 (fun k => insertionCutoff r (distance g y (X k)))) := by
  unfold minimumCutoff
  rw [Finset.inf'_eq_csInf_image]
  congr 1
  ext d
  simp only [Finset.coe_univ, Set.image_univ, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩

theorem continuous_minimumCutoff {j : ℕ} (g : Geometry) (r : ℝ) :
    Continuous (fun p : Config j × Point => minimumCutoff g r p.1 p.2) := by
  simp_rw [minimumCutoff_eq_inf']
  apply Continuous.finset_inf'_apply
  intro i _
  cases i with
  | none => exact continuous_const
  | some i =>
    exact (continuous_insertionCutoff r).comp ((continuous_distance g).comp
      (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)))

theorem continuous_rawOrbital {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : Continuous w.value) :
    Continuous (fun p : Config j × Point => rawOrbital g r w p.1 p.2) := by
  exact (hw.comp continuous_snd).mul (continuous_minimumCutoff g r)

end SFLean.Full.W.THW036

module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! Exceptional-support charging for Lemma 7.8, Step 5. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- Two charges on the shared rows and one on their permuted image suffice. -/
theorem b9_exceptional_support_charge {I : Type*} [DecidableEq I]
    (C A : Finset I) (π : Equiv.Perm I) (q : I → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : 1 ≤ c)
    (hq : ∀ i ∈ C, q i ≤
      (if i ∈ A then c ^ 2 else 1) * (if i ∈ A.image π then c else 1)) :
    (∏ i ∈ C, q i) ≤ c ^ (3 * A.card) := by
  calc
    (∏ i ∈ C, q i) ≤ ∏ i ∈ C,
        (if i ∈ A then c ^ 2 else 1) * (if i ∈ A.image π then c else 1) :=
      Finset.prod_le_prod hq
    _ = (∏ i ∈ C, if i ∈ A then c ^ 2 else 1) *
        (∏ i ∈ C, if i ∈ A.image π then c else 1) := Finset.prod_mul_distrib
    _ = (c ^ 2) ^ (C ∩ A).card * c ^ (C ∩ A.image π).card := by
      rw [Finset.prod_ite, Finset.prod_ite,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter]
      simp
    _ ≤ (c ^ 2) ^ A.card * c ^ A.card := by
      apply mul_le_mul'
      · exact pow_le_pow_right₀ (one_le_pow₀ hc) (Finset.card_le_card inter_subset_right)
      · apply pow_le_pow_right₀ hc
        exact (Finset.card_le_card inter_subset_right).trans (Finset.card_image_le)
    _ = c ^ (3 * A.card) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- Cancellation of the repeated current-matching mass. -/
theorem b9_ratio_splice {x y z : ℝ≥0∞} (hx : x ≠ 0) (hxt : x ≠ ⊤) :
    x / z * (y / x) = y / z := by
  calc
    x / z * (y / x) = (x * x⁻¹) * (y / z) := by simp only [div_eq_mul_inv]; ring
    _ = y / z := by rw [ENNReal.mul_inv_cancel hx hxt, one_mul]

/-- The scalar product is supported on the shared rows and their image. -/
theorem b9_scalar_ratio_charge {I : Type*} [DecidableEq I]
    (S T C : Finset I) (π : Equiv.Perm I) (z z₁ z₂ z₁₂ : I → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : 1 ≤ c) (hC : C ⊆ S ∪ T)
    (hz : ∀ i ∈ C, z i ≠ 0 ∧ z i ≠ ⊤ ∧ z₁₂ i ≠ 0 ∧ z₁₂ i ≠ ⊤)
    (hr₁ : ∀ i ∈ C, z₁ i / z₁₂ i ≤ c)
    (hr₂ : ∀ i ∈ C, z₂ i / z i ≤ c)
    (hr₃ : ∀ i ∈ C, z₂ i / z₁₂ i ≤ c)
    (he₁ : ∀ i ∈ S, i ∉ T → z₁₂ i = z₁ i)
    (he₂ : ∀ i ∈ T, i ∉ S → i ∉ (S ∩ T).image π → z₁₂ i = z₂ i) :
    (∏ i ∈ C, z i / z₁₂ i * (if i ∈ S then z₁ i / z i else 1) *
      (if i ∈ T then z₂ i / z i else 1)) ≤ c ^ (3 * (S ∩ T).card) := by
  apply b9_exceptional_support_charge C (S ∩ T) π _ c hc
  intro i hi
  obtain ⟨hz₀, hzt, hz₁₂₀, hz₁₂t⟩ := hz i hi
  by_cases hS : i ∈ S
  · by_cases hT : i ∈ T
    · simp only [hS, hT, mem_inter.mpr ⟨hS, hT⟩, ite_true]
      rw [b9_ratio_splice hz₀ hzt]
      calc
        z₁ i / z₁₂ i * (z₂ i / z i) ≤ c ^ 2 := by
          simpa [pow_two] using mul_le_mul' (hr₁ i hi) (hr₂ i hi)
        _ ≤ c ^ 2 * (if i ∈ (S ∩ T).image π then c else 1) := by
          exact le_mul_of_one_le_right' (by split_ifs <;> first | exact hc | exact le_rfl)
    · simp only [hS, hT, ite_true, ite_false, mul_one,
        show i ∉ S ∩ T from fun h => hT (mem_inter.mp h).2]
      rw [b9_ratio_splice hz₀ hzt, ← he₁ i hS hT, ENNReal.div_self hz₁₂₀ hz₁₂t]
      simp only [one_mul]
      split_ifs <;> first | exact hc | exact le_rfl
  · have hT : i ∈ T := (mem_union.mp (hC hi)).resolve_left hS
    simp only [hS, hT, ite_false, ite_true, mul_one,
      show i ∉ S ∩ T from fun h => hS (mem_inter.mp h).1]
    rw [b9_ratio_splice hz₀ hzt]
    simp only [one_mul]
    split_ifs with he
    · exact hr₃ i hi
    · rw [← he₂ i hT hS he, ENNReal.div_self hz₁₂₀ hz₁₂t]

/-- A row outside a selected list is fixed by its cyclic action. -/
theorem b9_perm_fixed_outside {I J Cell Grp : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq Cell] [DecidableEq Grp] {G : CellGeom Cell}
    {D : RowData I J Cell Grp} {a : Grp} (u : LabeledRoute G D a)
    {i : I} (hi : i ∉ u.selected) : u.perm i = i := by
  exact List.formPerm_apply_of_notMem (by simpa [LabeledRoute.selected, Labeling.selected] using hi)

/-- The inverse cyclic action also fixes every unselected row. -/
theorem b9_inv_fixed_outside {I J Cell Grp : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq Cell] [DecidableEq Grp] {G : CellGeom Cell}
    {D : RowData I J Cell Grp} {a : Grp} (u : LabeledRoute G D a)
    {i : I} (hi : i ∉ u.selected) : u.perm⁻¹ i = i := by
  apply u.perm.injective
  simpa using (b9_perm_fixed_outside u hi).symm

/-- The inverse action preserves the selected row set. -/
theorem b9_inv_mem_selected {I J Cell Grp : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq Cell] [DecidableEq Grp] {G : CellGeom Cell}
    {D : RowData I J Cell Grp} {a : Grp} (u : LabeledRoute G D a)
    {i : I} (hi : i ∈ u.selected) : u.perm⁻¹ i ∈ u.selected := by
  by_contra h
  have he := b9_perm_fixed_outside u h
  have : i = u.perm⁻¹ i := by simpa using he
  exact h (this ▸ hi)

/-- All changed composed assignments outside the shared rows are charged to their image. -/
theorem b9_composed_matching_exceptional_support {I J Cell Grp : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
    {G : CellGeom Cell} {D : RowData I J Cell Grp} {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    {i : I} (hi : i ∈ v.selected) (he : i ∉ (u.selected ∩ v.selected).image v.perm) :
    ract σ (u.perm⁻¹ * v.perm⁻¹) i = ract σ v.perm⁻¹ i := by
  have hk : v.perm⁻¹ i ∉ u.selected := by
    intro hk
    apply he
    exact mem_image.mpr ⟨v.perm⁻¹ i, mem_inter.mpr ⟨hk, b9_inv_mem_selected v hi⟩,
      by simp⟩
  have hfix : u.perm⁻¹ (v.perm⁻¹ i) = v.perm⁻¹ i := by
    apply u.perm.injective
    simpa using (b9_perm_fixed_outside u hk).symm
  simpa [ract, Equiv.Perm.mul_apply] using congrArg σ hfix

end SFLean.Surgery

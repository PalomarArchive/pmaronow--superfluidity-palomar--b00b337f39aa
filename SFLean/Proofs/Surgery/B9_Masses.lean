module

public import SFLean.Proofs.Surgery.B9_Charging

@[expose] public section

/-! Absorbed-mass ratios and their exceptional-support product. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- A global error of at most one half gives a positive remaining mass. -/
theorem b9_half_le_gap {η : ℝ≥0} (hη : η ≤ 1/2) : (1/2 : ℝ≥0) ≤ 1-η := by
  apply (le_tsub_iff_right (hη.trans (by norm_num : (1/2 : ℝ≥0) ≤ 1))).mpr
  calc
    (1/2 : ℝ≥0) + η ≤ 1/2 + 1/2 := by gcongr
    _ = 1 := by norm_num

/-- Uniform comparison of any two absorbed masses in the four matchings. -/
theorem b9_absorbed_ratio {lo hi η : ℝ≥0} (hlo : 0 < lo) (hη : η ≤ 1/2)
    {x y : ℝ≥0∞} (hx : x ≤ hi) (hy : ((1-η : ℝ≥0) : ℝ≥0∞) * lo ≤ y) :
    x / y ≤ ((2 * hi / lo : ℝ≥0) : ℝ≥0∞) := by
  have hgap := b9_half_le_gap hη
  have hg : 0 < 1-η := lt_of_lt_of_le (by norm_num) hgap
  have hl : (1-η)*lo ≠ 0 := ne_of_gt (mul_pos hg hlo)
  have hbound : hi ≤ (2*hi/lo) * ((1-η)*lo) := by
    have hc : (2*hi/lo)*lo = 2*hi := div_mul_cancel₀ _ hlo.ne'
    calc
      hi = (2*hi)*(1/2) := by ring
      _ ≤ (2*hi)*(1-η) := by gcongr
      _ = ((2*hi/lo)*lo)*(1-η) := by rw [hc]
      _ = (2*hi/lo)*((1-η)*lo) := by ring
  calc
    x/y ≤ (hi : ℝ≥0∞) / (((1-η)*lo : ℝ≥0) : ℝ≥0∞) := by
      exact ENNReal.div_le_div hx (by simpa using hy)
    _ = ((hi/((1-η)*lo) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_div hl).symm
    _ ≤ ((2*hi/lo : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr ((div_le_iff₀ (mul_pos hg hlo)).mpr hbound)

/-- The scalar charging base is at least one. -/
theorem b9_one_le_ratio_base {p : ComparisonData} (hp : MassParameters p) :
    (1 : ℝ≥0∞) ≤ ((2*p.zhi/p.zlo : ℝ≥0) : ℝ≥0∞) := by
  apply ENNReal.coe_le_coe.mpr
  apply (le_div_iff₀ hp.1).mpr
  simpa using hp.2.1.trans (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0) ≤ 2))

/-- The cube in the paper is exactly the three-charge scalar constant. -/
theorem b9_ratio_base_pow (p : ComparisonData) (n : ℕ) :
    (((2*p.zhi/p.zlo : ℝ≥0) : ℝ≥0∞)) ^ (3*n) = ENNReal.ofReal (p.G ^ n) := by
  have hr : (2*(p.zhi : ℝ)/p.zlo) = ((2*p.zhi/p.zlo : ℝ≥0) : ℝ) := by simp
  rw [ComparisonData.G, hr, ← pow_mul, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_coe_nnreal]

variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Lemma 7.8, Step 5: all exceptional mass ratios cost at most G per shared row. -/
theorem b9_four_mass_scalar_product (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hBall : BallBound G p.Rint p.Cint) (a b : Grp)
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P)
    (hA : SourceAccessible D u v σ) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω)
    (C : Finset I) (hC : C ⊆ u.selected ∪ v.selected) :
    let O := (u.selected ∪ v.selected)ᶜ
    let z := fun τ i => F.zhat τ O ω i
    (∏ i ∈ C, z σ i / z (ract σ (u.perm⁻¹*v.perm⁻¹)) i *
      (if i ∈ u.selected then z (ract σ u.perm⁻¹) i / z σ i else 1) *
      (if i ∈ v.selected then z (ract σ v.perm⁻¹) i / z σ i else 1)) ≤
      ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card) := by
  dsimp only
  let O := (u.selected ∪ v.selected)ᶜ
  let z := fun τ i => F.zhat τ O ω i
  have hm := (hM hSys hp hH hBall a b u v σ ω hA hω).1
  have hz : ∀ τ ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹,
      ract σ (u.perm⁻¹*v.perm⁻¹)} : Finset (I ≃ J)), ∀ i ∈ C,
      z τ i ≠ 0 ∧ z τ i ≠ ⊤ := by
    intro τ hτ i hi
    have hb := hm τ hτ i (hC hi)
    refine ⟨ne_of_gt (lt_of_lt_of_le ?_ hb.1), ne_top_of_le_ne_top ENNReal.coe_ne_top hb.2⟩
    have hgap : 0 < ((1-p.ηglob : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr (lt_of_lt_of_le (by norm_num) (b9_half_le_gap hp.2.2))
    exact ENNReal.mul_pos hgap.ne' (ENNReal.coe_pos.mpr hp.1).ne'
  have hr : ∀ τ ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹,
      ract σ (u.perm⁻¹*v.perm⁻¹)} : Finset (I ≃ J)),
      ∀ τ' ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹,
      ract σ (u.perm⁻¹*v.perm⁻¹)} : Finset (I ≃ J)), ∀ i ∈ C,
      z τ i / z τ' i ≤ ((2*p.zhi/p.zlo : ℝ≥0) : ℝ≥0∞) := by
    intro τ hτ τ' hτ' i hi
    exact b9_absorbed_ratio hp.1 hp.2.2 (hm τ hτ i (hC hi)).2 (hm τ' hτ' i (hC hi)).1
  rw [← b9_ratio_base_pow p]
  apply b9_scalar_ratio_charge u.selected v.selected C v.perm (z σ) (z (ract σ u.perm⁻¹)) (z (ract σ v.perm⁻¹))
    (z (ract σ (u.perm⁻¹*v.perm⁻¹))) _
    (b9_one_le_ratio_base hp) hC
  · intro i hi
    exact ⟨(hz σ (by simp) i hi).1, (hz σ (by simp) i hi).2,
      (hz _ (by simp) i hi).1, (hz _ (by simp) i hi).2⟩
  · exact hr _ (by simp) _ (by simp)
  · exact hr _ (by simp) _ (by simp)
  · exact hr _ (by simp) _ (by simp)
  · intro i _ hi
    have he : ract σ (u.perm⁻¹*v.perm⁻¹) i = ract σ u.perm⁻¹ i := by
      simp [ract, Equiv.Perm.mul_apply, b9_inv_fixed_outside v hi]
    simp only [z, Fiber.zhat, Fiber.absorbed, he]
  · intro i hi hni he
    have heq := b9_composed_matching_exceptional_support u v σ hi he
    simp only [z, Fiber.zhat, Fiber.absorbed, heq]

end SFLean.Surgery

module

public import SFLean.Proofs.Surgery.B9_Four

@[expose] public section

/-! Lemma 7.8, Steps 3–5, proved by exceptional-support charging. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- A selected normalizer is positive and finite on fully permitted configurations. -/
theorem b9_selected_normalizer_bounds (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hS : NearFarSandwichStatement G D F p) (hSys : System G D F)
    (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    (hA : SourceAccessible D u v σ) (z : I → P) (hz : F.PermittedOn σ univ z) :
    0 < F.ZS σ u.selected z ∧ F.ZS σ u.selected z ≠ ⊤ := by
  have hout : F.PermittedOn σ u.selectedᶜ z := fun i _ => hz i (mem_univ i)
  have hUout : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ z := fun i _ => hz i (mem_univ i)
  obtain ⟨hfar, hfart, _, hlo, hhi⟩ :=
    hS hSys hp hH hComp hBall a b u v σ hA σ (by simp) z hout
  have hm := (hM hSys hp hH hBall a b u v σ z hA hUout).1 σ (by simp)
  have hgap : 0 < ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (lt_of_lt_of_le (by norm_num) (b9_half_le_gap hComp.2))
  have hmass : ∀ i ∈ nearRows D p.R u v,
      0 < F.zhat σ (u.selected ∪ v.selected)ᶜ z i ∧
        F.zhat σ (u.selected ∪ v.selected)ᶜ z i ≠ ⊤ := by
    intro i hi
    have hb := hm i (mem_union_left _ (mem_filter.mp hi).1)
    refine ⟨lt_of_lt_of_le ?_ hb.1, ne_top_of_le_ne_top ENNReal.coe_ne_top hb.2⟩
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr (lt_of_lt_of_le (by norm_num)
      (b9_half_le_gap hp.2.2))).ne' (ENNReal.coe_pos.mpr hp.1).ne'
  constructor
  · apply lt_of_lt_of_le _ hlo
    apply ENNReal.mul_pos
    · apply (ENNReal.mul_pos _ _).ne'
      · exact (ENNReal.pow_pos hgap _).ne'
      · exact Finset.prod_ne_zero_iff.mpr fun i hi => (hmass i hi).1.ne'
    · exact hfar.ne'
  · apply ne_top_of_le_ne_top _ hhi
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i hi => (hmass i hi).2) hfart

/-- The complete positive-finite divisor clause of the frozen four-integral conclusion. -/
theorem b9_divisor_clause (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hS : NearFarSandwichStatement G D F p) (hSys : System G D F)
    (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    (hA : SourceAccessible D u v σ) :
    ∀ z : I → P, F.PermittedOn σ univ z →
      0 < F.ZS σ u.selected z ∧ F.ZS σ u.selected z ≠ ⊤ ∧
      0 < F.ZS σ v.selected z ∧ F.ZS σ v.selected z ≠ ⊤ := by
  intro z hz
  have hu := b9_selected_normalizer_bounds G D F p hM hS hSys hp hH hComp hBall a b u v σ hA z hz
  have hv := b9_selected_normalizer_bounds G D F p hM hS hSys hp hH hComp hBall b a v u σ
    ⟨hA.2, hA.1⟩ z hz
  exact ⟨hu.1, hu.2, hv.1, hv.2⟩

/-- The exact frozen B9 contract, with only its three dependency statements. -/
theorem node_b9 (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : NodeB9Statement G D F p := by
  intro hM hS hFactor hSys hp hH hComp hBall a b u v σ ω hA hω
  exact ⟨b9_divisor_clause G D F p hM hS hSys hp hH hComp hBall a b u v σ hA,
    b9_four_integral_bound G D F p hM hS hFactor hSys hp hH hComp hBall a b u v σ ω hA hω⟩

end SFLean.Surgery

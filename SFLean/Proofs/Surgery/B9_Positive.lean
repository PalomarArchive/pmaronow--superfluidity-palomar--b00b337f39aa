module

public import SFLean.Proofs.Surgery.B9_Union

@[expose] public section

/-! Positive finite factors used in the cancellation. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- The four absorbed masses are nonzero and finite on the selected union. -/
theorem b9_four_absorbed_valid (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hBall : BallBound G p.Rint p.Cint) (a b : Grp)
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P)
    (hA : SourceAccessible D u v σ) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    ∀ τ ∈ ({σ,ract σ u.perm⁻¹,ract σ v.perm⁻¹,ract σ (u.perm⁻¹*v.perm⁻¹)} : Finset (I ≃ J)),
      ∀ i ∈ u.selected ∪ v.selected,
      F.zhat τ (u.selected ∪ v.selected)ᶜ ω i ≠ 0 ∧
      F.zhat τ (u.selected ∪ v.selected)ᶜ ω i ≠ ⊤ := by
  have hm := (hM hSys hp hH hBall a b u v σ ω hA hω).1
  intro τ hτ i hi
  have hb := hm τ hτ i hi
  constructor
  · apply ne_of_gt (lt_of_lt_of_le _ hb.1)
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr
      (lt_of_lt_of_le (by norm_num) (b9_half_le_gap hp.2.2))).ne'
      (ENNReal.coe_pos.mpr hp.1).ne'
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hb.2

/-- A permitted outer configuration has a fully permitted extension. -/
theorem b9_permitted_extension (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hBall : BallBound G p.Rint p.Cint) (a b : Grp)
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P)
    (hA : SourceAccessible D u v σ) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    ∃ z : I → P, F.PermittedOn σ univ z ∧
      ∀ i ∈ (u.selected ∪ v.selected)ᶜ, z i = ω i := by
  let U := u.selected ∪ v.selected
  have hm := b9_four_absorbed_valid G D F p hM hSys hp hH hBall a b u v σ ω hA hω
  have hn : ∀ i ∈ U, (F.permitted i (σ i)).Nonempty := by
    intro i hi
    by_contra hn
    have he : F.permitted i (σ i) = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hzero := hSys.2.2.1.2.2.1 i (σ i)
    rw [he,Set.compl_empty] at hzero
    have hzhat : F.zhat σ Uᶜ ω i = 0 := by
      apply le_antisymm _ bot_le
      exact (Measure.restrict_apply_le _ _).trans (le_of_eq hzero)
    exact (hm σ (by simp) i hi).1 hzhat
  choose f hf using hn
  let z : I → P := fun i => if hi : i ∈ U then f i hi else ω i
  refine ⟨z, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ U
    · simpa [z,hi] using hf i hi
    · simpa [z,hi] using hω i (mem_compl.mpr hi)
  · intro i hi
    have hiU : i ∉ U := mem_compl.mp hi
    simp [z,hiU]

/-- All current/source far normalizers of the first route are positive and finite. -/
theorem b9_far_normalizers_valid (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hS : NearFarSandwichStatement G D F p) (hSys : System G D F)
    (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P)
    (hA : SourceAccessible D u v σ) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    ∀ τ ∈ ({σ,ract σ u.perm⁻¹} : Finset (I ≃ J)),
      F.ZBlock τ (u.selected ∪ v.selected)ᶜ (farRows D p.R u v) ∅ ω ≠ 0 ∧
      F.ZBlock τ (u.selected ∪ v.selected)ᶜ (farRows D p.R u v) ∅ ω ≠ ⊤ := by
  obtain ⟨z,hz,he⟩ := b9_permitted_extension G D F p hM hSys hp hH hBall a b u v σ ω hA hω
  intro τ hτ
  have hs := hS hSys hp hH hComp hBall a b u v σ hA τ hτ z (fun i _ => hz i (mem_univ i))
  dsimp only at hs
  rw [b9_far_block_congr F τ _ _ he] at hs
  exact ⟨hs.1.ne',hs.2.1⟩

/-- A finite product of nonzero finite masses remains nonzero and finite. -/
theorem b9_prod_valid (S : Finset I) (f : I → ℝ≥0∞)
    (hf : ∀ i ∈ S, f i ≠ 0 ∧ f i ≠ ⊤) :
    (∏ i ∈ S, f i) ≠ 0 ∧ (∏ i ∈ S, f i) ≠ ⊤ :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i hi => (hf i hi).1),
    ENNReal.prod_ne_top (fun i hi => (hf i hi).2)⟩

end SFLean.Surgery

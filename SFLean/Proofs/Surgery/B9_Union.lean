module

public import SFLean.Proofs.Surgery.B9_Blocks
public import SFLean.Proofs.Surgery.B9_Geometry

@[expose] public section

/-! Upper and lower normalizer comparisons on the selected row union. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Factor the two far blocks, whose joining checks are all trivial. -/
theorem b9_far_factor (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hSys : System G D F)
    (hH : FiberHypotheses G D F p) (hComp : ComparisonParameters p)
    (hFactor : BlockFactorizationStatement F) (a b : Grp)
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (τ : I ≃ J) (ω : I → P) :
    let O := (u.selected ∪ v.selected)ᶜ
    let T := farRows D p.R u v
    let T' := farRows D p.R v u
    F.ZBlock τ O (T ∪ T') ∅ ω = F.ZBlock τ O T ∅ ω * F.ZBlock τ O T' ∅ ω := by
  dsimp only
  have hpart := b9_near_far_partition hSys.1 u v p.R
  have hTU : farRows D p.R u v ∪ farRows D p.R v u ⊆ u.selected ∪ v.selected :=
    union_subset (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
  apply hFactor hSys.2.2.1 τ _ _ _ ω
  · exact disjoint_compl_left.mono_right hTU
  · exact hpart.2.2
  · intro i hi k hk
    have hne : i ≠ k := by
      intro he; exact (Finset.disjoint_left.mp hpart.2.2 hi) (he ▸ hk)
    apply hH.1 i k hne
    exact lt_of_le_of_lt (le_max_left _ _ |>.trans hComp.1)
      (b9_far_distance u v p.R hi (mem_sdiff.mp hk).1)

/-- Delete the near union from the current matching's absorbed block integral. -/
theorem b9_union_upper (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hSys : System G D F)
    (hH : FiberHypotheses G D F p) (hComp : ComparisonParameters p)
    (hFactor : BlockFactorizationStatement F) (a b : Grp)
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (τ : I ≃ J) (ω : I → P) :
    let O := (u.selected ∪ v.selected)ᶜ
    let C := nearRows D p.R u v ∪ nearRows D p.R v u
    F.ZS τ (u.selected ∪ v.selected) ω ≤ (∏ i ∈ C, F.zhat τ O ω i) *
      F.ZBlock τ O (farRows D p.R u v) ∅ ω * F.ZBlock τ O (farRows D p.R v u) ∅ ω := by
  dsimp only
  let U := u.selected ∪ v.selected
  let O := Uᶜ
  let C := nearRows D p.R u v ∪ nearRows D p.R v u
  let T := farRows D p.R u v ∪ farRows D p.R v u
  let μ := fun i => F.absorbed τ O ω i
  letI (i : I) : IsFiniteMeasure (μ i) := by
    letI : IsFiniteMeasure (F.K i (τ i)) := hSys.2.2.1.1 i (τ i)
    dsimp [μ,Fiber.absorbed]; infer_instance
  have hpart := b9_near_far_partition hSys.1 u v p.R
  have hU : T ∪ C = U := hpart.1
  have hb := b9_block_upper F hSys.2.2.1 μ T C hpart.2.1 ω
  have hupper : F.ZS τ U ω ≤ (∏ i ∈ C, F.zhat τ O ω i) * F.ZBlock τ O T ∅ ω := by
    rw [b9_union_absorbed F hSys.2.2.1, Fiber.ZBlock, Fiber.ZBlock,
      b9_empty_block_integrand, b9_empty_block_integrand]
    change lmarginal μ U (F.Φin U) ω ≤ (∏ i ∈ C, μ i Set.univ) * lmarginal μ T (F.Φin T) ω
    simpa only [hU] using hb
  calc
    _ ≤ _ := hupper
    _ = _ := by rw [b9_far_factor G D F p hSys hH hComp hFactor a b u v τ ω]; ring

/-- The absorbed union at the composed matching retains the stated near-row factor. -/
theorem b9_union_lower (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (hFactor : BlockFactorizationStatement F) (a b : Grp)
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P)
    (hA : SourceAccessible D u v σ) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    let U := u.selected ∪ v.selected
    let O := Uᶜ
    let C := nearRows D p.R u v ∪ nearRows D p.R v u
    let τ := ract σ (u.perm⁻¹*v.perm⁻¹)
    ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) ^ C.card * (∏ i ∈ C, F.zhat τ O ω i) *
      F.ZBlock (ract σ u.perm⁻¹) O (farRows D p.R u v) ∅ ω *
      F.ZBlock (ract σ v.perm⁻¹) O (farRows D p.R v u) ∅ ω ≤ F.ZS τ U ω := by
  dsimp only
  let U := u.selected ∪ v.selected
  let O := Uᶜ
  let C := nearRows D p.R u v ∪ nearRows D p.R v u
  let T := farRows D p.R u v ∪ farRows D p.R v u
  let τ := ract σ (u.perm⁻¹*v.perm⁻¹)
  let μ := fun i => F.absorbed τ O ω i
  let N := 2*p.Cint-1
  letI (i : I) : IsFiniteMeasure (μ i) := by
    letI : IsFiniteMeasure (F.K i (τ i)) := hSys.2.2.1.1 i (τ i)
    dsimp [μ,Fiber.absorbed]; infer_instance
  have hpart := b9_near_far_partition hSys.1 u v p.R
  have hU : T ∪ C = U := hpart.1
  have hTU : T ⊆ U := by rw [← hU]; exact subset_union_left
  have hCU : C ⊆ U := by rw [← hU]; exact subset_union_right
  have hωτ : F.PermittedOn τ O ω := by
    intro k hk
    change ω k ∈ F.permitted k (ract σ (u.perm⁻¹*v.perm⁻¹) k)
    rw [b9_composed_outside u v σ (mem_compl.mp hk)]
    exact hω k hk
  have hnull : ∀ k ∈ U, μ k (F.permitted k (τ k))ᶜ = 0 := by
    intro k _
    apply le_antisymm _ bot_le
    exact (Measure.restrict_apply_le _ _).trans (le_of_eq (hSys.2.2.1.2.2.1 k (τ k)))
  have hn := (hM hSys hp hH hBall a b u v σ ω hA hω).2
  have hbudget : 2*(N : ℝ≥0)*p.η1 ≤ p.ηloc := by
    have hN : (N : ℝ≥0) ≤ 2*(p.Cint : ℝ≥0) := by exact_mod_cast (Nat.sub_le (2*p.Cint) 1)
    calc
      _ ≤ 2*(2*(p.Cint : ℝ≥0))*p.η1 := by gcongr
      _ = _ := by unfold ComparisonData.ηloc; ring
  have hrow : ∀ i ∈ U, ∀ W : Finset I, W ⊆ U → i ∉ W →
      ∀ z : I → P, (∀ k ∈ W, z k ∈ F.permitted k (τ k)) →
      ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) * μ i Set.univ ≤
        μ i {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k} := by
    intro i hi W hWU hiW z hz
    apply b9_absorbed_row_retention G D F p hSys.2.2.1 hp hH hComp τ O ω hωτ i
      (by simpa only [O,mem_compl,not_not] using hi) (b9_composed_crossed hSys.1 u v σ hA hi)
      W hiW z hz N _ hbudget
    apply (Finset.card_le_card _).trans (hn i hi)
    intro k hk
    obtain ⟨hkW,hd⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hWU hkW,ne_of_mem_of_not_mem hkW hiW,hd⟩
  have hb := b9_block_lower F hSys.2.2.1 μ (fun k => F.permitted k (τ k)) U T C
    hTU hCU hpart.2.1 hnull ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) hrow ω
  have hlo : ((1-p.ηloc : ℝ≥0) : ℝ≥0∞)^C.card * (∏ i ∈ C, F.zhat τ O ω i) *
      F.ZBlock τ O T ∅ ω ≤ F.ZS τ U ω := by
    rw [b9_union_absorbed F hSys.2.2.1, Fiber.ZBlock, Fiber.ZBlock,
      b9_empty_block_integrand, b9_empty_block_integrand]
    change _ * (∏ i ∈ C, μ i Set.univ) * lmarginal μ T (F.Φin T) ω ≤ lmarginal μ U (F.Φin U) ω
    simpa only [hU] using hb
  have h1 : F.ZBlock τ O (farRows D p.R u v) ∅ ω =
      F.ZBlock (ract σ u.perm⁻¹) O (farRows D p.R u v) ∅ ω := by
    apply b9_block_matching_congr
    intro i hi
    have hn := Finset.disjoint_left.mp (b9_far_disjoint hSys.1 u v p.R) hi
    change σ (u.perm⁻¹ (v.perm⁻¹ i)) = σ (u.perm⁻¹ i)
    rw [b9_inv_fixed_outside v hn]
  have h2 : F.ZBlock τ O (farRows D p.R v u) ∅ ω =
      F.ZBlock (ract σ v.perm⁻¹) O (farRows D p.R v u) ∅ ω := by
    apply b9_block_matching_congr
    exact fun i hi => b9_composed_far hSys.1 u v p.R ((le_max_right _ _).trans hComp.1) σ hi
  rw [b9_far_factor G D F p hSys hH hComp hFactor a b u v τ ω, h1, h2] at hlo
  simpa only [mul_assoc] using hlo

end SFLean.Surgery

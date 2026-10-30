module

public import SFLean.Proofs.Surgery.B3_Blocks

@[expose] public section

/-!
# Lemma 7.3(1): deletion and global insertion
Source: `06-surgery.tex`, lines 123–159, frozen at `edaf382`.
The proof peels one integrated row and compares its inner integral before iterating.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [MeasurableSpace P]
namespace B3

/-- Deleting one integrated row removes only checks bounded by one. -/
theorem one_row_upper (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (O S X : Finset I) (ω : I → P) (i : I)
    (hiS : i ∉ S) (hiX : i ∉ X) :
    F.ZBlock τ O (insert i S) X ω ≤ F.zhat τ O ω i * F.ZBlock τ O S X ω := by
  haveI (k : I) (j : J) : IsFiniteMeasure (F.K k j) := hF.1 k j
  haveI (k : I) : IsFiniteMeasure (F.absorbed τ O ω k) := by
    dsimp [Fiber.absorbed]; infer_instance
  unfold Fiber.ZBlock
  rw [lmarginal_insert' _ (measurable_passBlock F hF _ _) hiS,
    ← marginal_const_mul (measurable_passBlock F hF S X)]
  apply lmarginal_mono
  intro z
  dsimp only
  rw [inner_eq F hF τ O S X ω z i hiS hiX]
  calc
    _ ≤ (F.passBlock S X).indicator (1 : (I → P) → ℝ≥0∞) z * F.zhat τ O ω i :=
      mul_le_mul_right (measure_mono (Set.subset_univ _)) _
    _ = _ := mul_comm _ _

/-- For a crossed row, (H3) bounds the inner integral on supported configurations. -/
theorem one_row_lower (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (hF : FiberLaws F) (η : ℝ≥0) (h3 : H3at G D F η)
    (τ : I ≃ J) (O S X : Finset I) (ω : I → P) (i : I)
    (hiO : i ∉ O) (hiS : i ∉ S) (hiX : i ∉ X)
    (hOS : Disjoint O S) (hSX : Disjoint S X)
    (hO : F.PermittedOn τ O ω) (hX : F.PermittedOn τ X ω)
    (hi : crossed G D i (τ i)) :
    ((1-η : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i * F.ZBlock τ O S X ω ≤
      F.ZBlock τ O (insert i S) X ω := by
  haveI (k : I) (j : J) : IsFiniteMeasure (F.K k j) := hF.1 k j
  haveI (k : I) : IsFiniteMeasure (F.absorbed τ O ω k) := by
    dsimp [Fiber.absorbed]; infer_instance
  unfold Fiber.ZBlock
  rw [lmarginal_insert' _ (measurable_passBlock F hF _ _) hiS,
    ← marginal_const_mul (measurable_passBlock F hF S X)]
  apply marginal_mono_supported (Pm := fun k => F.permitted k (τ k))
    (fun k _ => absorbed_null F hF τ O ω k) ω
  intro z hz hfix
  rw [inner_eq F hF τ O S X ω z i hiS hiX]
  by_cases hp : z ∈ F.passBlock S X
  · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one, one_mul]
    have hzO : ∀ k ∈ O, z k = ω k := by
      intro k hk
      exact hfix k (fun h => (disjoint_left.mp hOS) hk h)
    rw [absorbed_rowChecks F hF τ O (S ∪ X) ω z i hzO]
    apply (mul_le_mul_right (zhat_le F τ O ω i) _).trans
    apply h3 τ i hi (O ∪ (S ∪ X)) (by simp [hiO, hiS, hiX]) z
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · rw [hzO k hk]; exact hO k hk
    · rcases mem_union.mp hk with hk | hk
      · exact hz k hk
      · rw [hfix k (fun h => (disjoint_left.mp hSX) h hk)]
        exact hX k hk
  · simp only [Set.indicator_of_notMem hp, mul_zero, zero_mul, le_refl]

/-- Iterating the one-row deletion inequality over a finite integrated set. -/
theorem peel_upper (f : Finset I → ℝ≥0∞) (z : I → ℝ≥0∞) (W : Finset I) :
    ∀ W₀ ⊆ W,
      (∀ S i, W₀ ⊆ S → insert i S ⊆ W → i ∉ S → f (insert i S) ≤ z i * f S) →
      f W ≤ (∏ i ∈ W \ W₀, z i) * f W₀ := by
  refine Finset.strongInductionOn W ?_
  intro W ih W₀ hsub hstep
  by_cases heq : W = W₀
  · subst W; simp
  have hnsub : ¬ W ⊆ W₀ := fun h => heq (Subset.antisymm h hsub)
  obtain ⟨i, hiW, hi₀⟩ := Finset.not_subset.mp hnsub
  have hsub' : W₀ ⊆ W.erase i := by
    intro k hk
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hk hi₀, hsub hk⟩
  have hrec := ih (W.erase i) (erase_ssubset hiW) W₀ hsub'
    (fun S k h0 hS hk => hstep S k h0 (hS.trans (erase_subset _ _)) hk)
  have hdiff : W \ W₀ = insert i (W.erase i \ W₀) := by
    rw [← insert_sdiff_of_notMem _ hi₀, insert_erase hiW]
  calc
    f W = f (insert i (W.erase i)) := by rw [insert_erase hiW]
    _ ≤ z i * f (W.erase i) :=
      hstep _ i hsub' (by rw [insert_erase hiW]) (notMem_erase i W)
    _ ≤ z i * ((∏ k ∈ W.erase i \ W₀, z k) * f W₀) := mul_le_mul_right hrec _
    _ = _ := by rw [hdiff, prod_insert (by simp)]; ac_rfl

/-- Iterating one-row lower bounds, with their row weights kept in a product. -/
theorem peel_lower (f : Finset I → ℝ≥0∞) (z : I → ℝ≥0∞) (W : Finset I) :
    ∀ W₀ ⊆ W,
      (∀ S i, W₀ ⊆ S → insert i S ⊆ W → i ∉ S → z i * f S ≤ f (insert i S)) →
      (∏ i ∈ W \ W₀, z i) * f W₀ ≤ f W := by
  refine Finset.strongInductionOn W ?_
  intro W ih W₀ hsub hstep
  by_cases heq : W = W₀
  · subst W; simp
  have hnsub : ¬ W ⊆ W₀ := fun h => heq (Subset.antisymm h hsub)
  obtain ⟨i, hiW, hi₀⟩ := Finset.not_subset.mp hnsub
  have hsub' : W₀ ⊆ W.erase i := by
    intro k hk
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hk hi₀, hsub hk⟩
  have hrec := ih (W.erase i) (erase_ssubset hiW) W₀ hsub'
    (fun S k h0 hS hk => hstep S k h0 (hS.trans (erase_subset _ _)) hk)
  have hdiff : W \ W₀ = insert i (W.erase i \ W₀) := by
    rw [← insert_sdiff_of_notMem _ hi₀, insert_erase hiW]
  calc
    (∏ k ∈ W \ W₀, z k) * f W₀ =
        z i * ((∏ k ∈ W.erase i \ W₀, z k) * f W₀) := by
      rw [hdiff, prod_insert (by simp)]; ac_rfl
    _ ≤ z i * f (W.erase i) := mul_le_mul_right hrec _
    _ ≤ f (insert i (W.erase i)) :=
      hstep _ i hsub' (by rw [insert_erase hiW]) (notMem_erase i W)
    _ = f W := by rw [insert_erase hiW]

end B3

variable [Fintype J] [DecidableEq J] [DecidableEq Cell] [DecidableEq Grp]

/-- The frozen deletion, absorbed-mass, and global insertion contract. -/
theorem node_b3 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (p : ComparisonData) : NodeB3Statement G D F p := by
  intro _ _ _ hsys _ h3 τ O W X W₀ ω hsetup
  rcases hsetup with ⟨hOW, hOX, hWX, hsub, hO, hX⟩
  have hF : FiberLaws F := hsys.2.2.1
  constructor
  · apply B3.peel_upper (fun S => F.ZBlock τ O S X ω) (F.zhat τ O ω) W W₀ hsub
    intro S i _ hSW hiS
    exact B3.one_row_upper F hF τ O S X ω i hiS
      (fun hiX => (disjoint_left.mp hWX) (hSW (mem_insert_self _ _)) hiX)
  · intro hcross
    constructor
    · intro i hi
      have hiO : i ∉ O := fun hiO => (disjoint_left.mp hOW) hiO (mem_sdiff.mp hi).1
      constructor
      · rw [B3.zhat_eq]
        exact h3 τ i (hcross i hi) O hiO ω hO
      · exact B3.zhat_le F τ O ω i
    · have hlow := B3.peel_lower (fun S => F.ZBlock τ O S X ω)
        (fun i => ((1-p.ηglob : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i) W W₀ hsub
      have hsteps : ∀ S i, W₀ ⊆ S → insert i S ⊆ W → i ∉ S →
          (((1-p.ηglob : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i) * F.ZBlock τ O S X ω ≤
            F.ZBlock τ O (insert i S) X ω := by
        intro S i h0 hSW hiS
        have hiW := hSW (mem_insert_self i S)
        have hS : S ⊆ W := (subset_insert i S).trans hSW
        exact B3.one_row_lower G D F hF p.ηglob h3 τ O S X ω i
          (fun hiO => (disjoint_left.mp hOW) hiO hiW) hiS
          (fun hiX => (disjoint_left.mp hWX) hiW hiX)
          (hOW.mono_right hS) (hWX.mono_left hS) hO hX
          (hcross i (mem_sdiff.mpr ⟨hiW, fun hi0 => hiS (h0 hi0)⟩))
      simpa only [prod_mul_distrib, prod_const] using hlow hsteps

end SFLean.Surgery

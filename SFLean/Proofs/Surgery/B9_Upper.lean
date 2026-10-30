module

public import SFLean.Proofs.Surgery.B9_Masses

@[expose] public section

/-! The first upper bound in Lemma 7.8, Step 3. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Absorbed masses depend only on the fixed opponent coordinates. -/
theorem b9_zhat_congr (F : Fiber I J P) (τ : I ≃ J) (O : Finset I)
    {x y : I → P} (hxy : ∀ i ∈ O, x i = y i) (i : I) :
    F.zhat τ O x i = F.zhat τ O y i := by
  unfold Fiber.zhat Fiber.absorbed
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h k hk; rw [← hxy k hk]; exact h k hk
  · intro h k hk; rw [hxy k hk]; exact h k hk

/-- A block with no fixed internal opponents depends only on its absorbed coordinates. -/
theorem b9_far_block_congr (F : Fiber I J P) (τ : I ≃ J) (O W : Finset I)
    {x y : I → P} (hxy : ∀ i ∈ O, x i = y i) :
    F.ZBlock τ O W ∅ x = F.ZBlock τ O W ∅ y := by
  have hμ : (fun i => F.absorbed τ O x i) = fun i => F.absorbed τ O y i := by
    funext i
    unfold Fiber.absorbed
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h k hk; rw [← hxy k hk]; exact h k hk
    · intro h k hk; rw [hxy k hk]; exact h k hk
  unfold Fiber.ZBlock
  rw [hμ]
  unfold lmarginal
  apply lintegral_congr
  intro z
  have he : Function.updateFinset x W z ∈ F.passBlock W ∅ ↔
      Function.updateFinset y W z ∈ F.passBlock W ∅ := by
    constructor <;> rintro ⟨h, _⟩ <;> refine ⟨?_, by simp⟩ <;>
      intro i hi k hk hki <;>
      simpa [Function.updateFinset, hi, hk] using h i hi k hk hki
  simp [Set.indicator, he]

/-- Measurability of the check indicator used by the conditional integral. -/
theorem b9_measurable_check (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) :
    Measurable (F.Φ S) := by
  have he : F.passSet S = ⋂ i ∈ S, ⋂ k, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [Fiber.passSet]
  apply measurable_one.indicator
  rw [he]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

/-- The near/far bounds give a ratio independent of all integrated coordinates. -/
theorem b9_conditional_ratio_upper (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hS : NearFarSandwichStatement G D F p)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    (hA : SourceAccessible D u v σ) (ω z : I → P)
    (hz : F.PermittedOn σ univ z)
    (hωz : ∀ i ∈ (u.selected ∪ v.selected)ᶜ, z i = ω i) :
    let O := (u.selected ∪ v.selected)ᶜ
    let C := nearRows D p.R u v
    let T := farRows D p.R u v
    F.ZS (ract σ u.perm⁻¹) u.selected z / F.ZS σ u.selected z ≤
      ((∏ i ∈ C, F.zhat (ract σ u.perm⁻¹) O ω i) *
        F.ZBlock (ract σ u.perm⁻¹) O T ∅ ω) /
      (((1-p.ηloc : ℝ≥0) : ℝ≥0∞) ^ C.card * (∏ i ∈ C, F.zhat σ O ω i) *
        F.ZBlock σ O T ∅ ω) := by
  dsimp only
  have hout : F.PermittedOn σ u.selectedᶜ z := fun i _ => hz i (mem_univ i)
  have hlo := (hS hSys hp hH hComp hBall a b u v σ hA σ (by simp) z hout).2.2.2.1
  have hhi := (hS hSys hp hH hComp hBall a b u v σ hA
    (ract σ u.perm⁻¹) (by simp) z hout).2.2.2.2
  have he (τ : I ≃ J) :
      (∏ i ∈ nearRows D p.R u v, F.zhat τ (u.selected ∪ v.selected)ᶜ z i) =
      ∏ i ∈ nearRows D p.R u v, F.zhat τ (u.selected ∪ v.selected)ᶜ ω i := by
    apply Finset.prod_congr rfl
    intro i _
    exact b9_zhat_congr F τ _ hωz i
  rw [he, b9_far_block_congr F σ _ _ hωz] at hlo
  rw [he, b9_far_block_congr F (ract σ u.perm⁻¹) _ _ hωz] at hhi
  exact ENNReal.div_le_div hhi hlo

set_option maxHeartbeats 800000 in
/-- Step 3 before deleting near rows: integrate the two constant sandwich quotients. -/
theorem b9_four_integral_upper (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hS : NearFarSandwichStatement G D F p)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    (ω : I → P) (hA : SourceAccessible D u v σ)
    (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    let O := (u.selected ∪ v.selected)ᶜ
    let C := nearRows D p.R u v
    let C' := nearRows D p.R v u
    let T := farRows D p.R u v
    let T' := farRows D p.R v u
    let B := fun τ A W => (∏ i ∈ A, F.zhat τ O ω i) * F.ZBlock τ O W ∅ ω
    let L := fun A => ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) ^ A.card
    fourIntegral D F u v σ ω ≤
      (B (ract σ u.perm⁻¹) C T / (L C * B σ C T) *
        (B (ract σ v.perm⁻¹) C' T' / (L C' * B σ C' T'))) *
        F.ZS σ (u.selected ∪ v.selected) ω := by
  dsimp only
  let U := u.selected ∪ v.selected
  let O := Uᶜ
  let B := fun τ A W => (∏ i ∈ A, F.zhat τ O ω i) * F.ZBlock τ O W ∅ ω
  let L := fun (A : Finset I) => ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) ^ A.card
  let K := B (ract σ u.perm⁻¹) (nearRows D p.R u v) (farRows D p.R u v) /
      (L (nearRows D p.R u v) * B σ (nearRows D p.R u v) (farRows D p.R u v)) *
      (B (ract σ v.perm⁻¹) (nearRows D p.R v u) (farRows D p.R v u) /
      (L (nearRows D p.R v u) * B σ (nearRows D p.R v u) (farRows D p.R v u)))
  change fourIntegral D F u v σ ω ≤ K * F.ZS σ U ω
  letI (i : I) : IsFiniteMeasure (F.K i (σ i)) := hSys.2.2.1.1 i (σ i)
  have hall : ∀ᵐ y ∂(Measure.pi fun i : U => F.K i (σ i)),
      ∀ i : U, y i ∈ F.permitted i (σ i) := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ z ∂F.K i (σ i), z ∈ F.permitted i (σ i) := by
      rw [ae_iff]
      exact hSys.2.2.1.2.2.1 i (σ i)
    exact (Measure.tendsto_eval_ae_ae (μ := fun j : U => F.K j (σ j))).eventually hi
  change (∫⁻ y : (i : U) → P, F.Φ U (updateFinset ω U y) *
      (F.ZS (ract σ u.perm⁻¹) u.selected (updateFinset ω U y) /
        F.ZS σ u.selected (updateFinset ω U y)) *
      (F.ZS (ract σ v.perm⁻¹) v.selected (updateFinset ω U y) /
        F.ZS σ v.selected (updateFinset ω U y)) ∂Measure.pi (fun i : U => F.K i (σ i))) ≤
      K * F.ZS σ U ω
  calc
    _ ≤ ∫⁻ y : (i : U) → P, K * F.Φ U (updateFinset ω U y)
        ∂Measure.pi (fun i : U => F.K i (σ i)) := by
      apply lintegral_mono_ae
      filter_upwards [hall] with y hy
      let z := updateFinset ω U y
      have hz : F.PermittedOn σ univ z := by
        intro i _
        by_cases hi : i ∈ U
        · simpa [z, updateFinset, hi] using hy ⟨i, hi⟩
        · simpa [z, updateFinset, hi] using hω i (mem_compl.mpr hi)
      have he : ∀ i ∈ O, z i = ω i := by
        intro i hi; simp [z, updateFinset, mem_compl.mp hi]
      have hu := b9_conditional_ratio_upper G D F p hS hSys hp hH hComp hBall
        a b u v σ hA ω z hz he
      have hv := b9_conditional_ratio_upper G D F p hS hSys hp hH hComp hBall
        b a v u σ ⟨hA.2,hA.1⟩ ω z hz (by simpa only [O, U, union_comm] using he)
      change F.Φ U z * _ * _ ≤ K * F.Φ U z
      dsimp only at hu hv
      simp only [union_comm v.selected u.selected] at hv
      have hb := mul_le_mul' hu hv
      have hh := mul_le_mul' le_rfl hb (a := F.Φ U z)
      simpa only [K, B, L, O, U, mul_assoc, mul_comm, mul_left_comm] using hh
    _ = _ := by
      exact lintegral_const_mul K ((b9_measurable_check F hSys.2.2.1 U).comp measurable_updateFinset)

end SFLean.Surgery

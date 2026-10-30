module

public import SFLean.Proofs.Surgery.B9_Cancellation

@[expose] public section

/-! Assembly of the conditional four-matching inequality. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- Replace the combined near-row exponent by the printed four-encounter exponent. -/
theorem b9_loss_bound (p : ComparisonData) (hComp : ComparisonParameters p)
    (n J : ℕ) (hn : n ≤ 4*J) :
    ((((1-p.ηloc : ℝ≥0) : ℝ≥0∞))^n)⁻¹ ≤ ENNReal.ofReal (encounterLoss p.ηloc J) := by
  have hη : p.ηloc ≤ 1 := hComp.2.trans (by norm_num)
  have hηr : (p.ηloc : ℝ) ≤ 1/2 := by exact_mod_cast hComp.2
  have hpos : 0 < 1-(p.ηloc : ℝ) := by linarith
  have he : ENNReal.ofReal (1-(p.ηloc : ℝ)) = ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_one, ← NNReal.coe_sub hη, ENNReal.ofReal_coe_nnreal]
  have hg : (((1-p.ηloc : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
    exact_mod_cast (tsub_le_self : (1-p.ηloc : ℝ≥0) ≤ 1)
  unfold encounterLoss
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hpos _),ENNReal.ofReal_pow hpos.le,he]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right_of_le_one' hg hn)

variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

set_option maxHeartbeats 800000 in
/-- Equation (7.9), with the exceptional-support scalar product and all factors canceled. -/
theorem b9_four_integral_bound (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hM : FourMassesStatement G D F p)
    (hS : NearFarSandwichStatement G D F p) (hFactor : BlockFactorizationStatement F)
    (hSys : System G D F) (hp : MassParameters p) (hH : FiberHypotheses G D F p)
    (hComp : ComparisonParameters p) (hBall : BallBound G p.Rint p.Cint)
    (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (ω : I → P)
    (hA : SourceAccessible D u v σ) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    fourIntegral D F u v σ ω ≤
      ENNReal.ofReal (p.G^(u.selected ∩ v.selected).card *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
      F.ZS (ract σ (u.perm⁻¹*v.perm⁻¹)) (u.selected ∪ v.selected) ω := by
  let U := u.selected ∪ v.selected
  let O := Uᶜ
  let C₁ := nearRows D p.R u v
  let C₂ := nearRows D p.R v u
  let C := C₁ ∪ C₂
  let T₁ := farRows D p.R u v
  let T₂ := farRows D p.R v u
  let τ := ract σ (u.perm⁻¹*v.perm⁻¹)
  let g : ℝ≥0∞ := ((1-p.ηloc : ℝ≥0) : ℝ≥0∞)
  let z := fun ρ i => F.zhat ρ O ω i
  let P₀ := fun ρ A => ∏ i ∈ A, z ρ i
  let f := fun ρ W => F.ZBlock ρ O W ∅ ω
  have hC₁ : C₁ ⊆ U := (filter_subset _ _).trans subset_union_left
  have hC₂ : C₂ ⊆ U := (filter_subset _ _).trans subset_union_right
  have hC : C ⊆ U := union_subset hC₁ hC₂
  have hz := b9_four_absorbed_valid G D F p hM hSys hp hH hBall a b u v σ ω hA hω
  have hP : ∀ ρ ∈ ({σ,ract σ u.perm⁻¹,ract σ v.perm⁻¹,τ} : Finset (I ≃ J)),
      ∀ A ⊆ U, P₀ ρ A ≠ 0 ∧ P₀ ρ A ≠ ⊤ := by
    intro ρ hρ A hAU
    apply b9_prod_valid
    exact fun i hi => hz ρ hρ i (hAU hi)
  have hf₁ := b9_far_normalizers_valid G D F p hM hS hSys hp hH hComp hBall a b u v σ ω hA hω
  have hf₂ := b9_far_normalizers_valid G D F p hM hS hSys hp hH hComp hBall b a v u σ ω
    ⟨hA.2,hA.1⟩ (by simpa only [union_comm] using hω)
  simp only [union_comm v.selected u.selected] at hf₂
  have hg : g ≠ 0 ∧ g ≠ ⊤ :=
    ⟨(ENNReal.coe_pos.mpr (lt_of_lt_of_le (by norm_num) (b9_half_le_gap hComp.2))).ne',
      ENNReal.coe_ne_top⟩
  have hv : ∀ x ∈ ({g,P₀ (ract σ u.perm⁻¹) C₁,P₀ (ract σ v.perm⁻¹) C₂,P₀ σ C,P₀ τ C,
      P₀ σ C₁,P₀ σ C₂,f σ T₁,f σ T₂,f (ract σ u.perm⁻¹) T₁,f (ract σ v.perm⁻¹) T₂} : Finset ℝ≥0∞),
      x ≠ 0 ∧ x ≠ ⊤ := by
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨hg,hP _ (by simp) C₁ hC₁,hP _ (by simp) C₂ hC₂,hP _ (by simp) C hC,
      hP _ (by simp) C hC,hP _ (by simp) C₁ hC₁,hP _ (by simp) C₂ hC₂,
      hf₁ _ (by simp),hf₂ _ (by simp),hf₁ _ (by simp),hf₂ _ (by simp)⟩
  have hscalar := b9_four_mass_scalar_product G D F p hM hSys hp hH hBall a b u v σ ω hA hω C hC
  change (∏ i ∈ C, z σ i / z τ i * (if i ∈ u.selected then z (ract σ u.perm⁻¹) i / z σ i else 1) *
    (if i ∈ v.selected then z (ract σ v.perm⁻¹) i / z σ i else 1)) ≤ _ at hscalar
  rw [b9_scalar_product_identity C u.selected v.selected _ _ _ _
    (fun i hi => ⟨(hz σ (by simp) i (hC hi)).2,(hz τ (by simp [τ]) i (hC hi)).2⟩)] at hscalar
  have hCS : C ∩ u.selected = C₁ := b9_near_union_inter hSys.1 u v p.R
  have hCT : C ∩ v.selected = C₂ := by
    simpa only [C,C₁,C₂,union_comm] using b9_near_union_inter hSys.1 v u p.R
  rw [hCS,hCT] at hscalar
  have hb := b9_normalizer_combine g (P₀ (ract σ u.perm⁻¹) C₁) (P₀ (ract σ v.perm⁻¹) C₂)
    (P₀ σ C) (P₀ τ C) (P₀ σ C₁) (P₀ σ C₂) (f σ T₁) (f σ T₂)
    (f (ract σ u.perm⁻¹) T₁) (f (ract σ v.perm⁻¹) T₂)
    (fourIntegral D F u v σ ω) (F.ZS σ U ω) (F.ZS τ U ω)
    (ENNReal.ofReal (p.G^(u.selected ∩ v.selected).card)) C₁.card C₂.card C.card hv
    (by simpa only [g,P₀,f,z,O,U,C₁,C₂,T₁,T₂,mul_assoc] using
      b9_four_integral_upper G D F p hS hSys hp hH hComp hBall a b u v σ ω hA hω)
    (b9_union_upper G D F p hSys hH hComp hFactor a b u v σ ω)
    (b9_union_lower G D F p hM hSys hp hH hComp hBall hFactor a b u v σ ω hA hω) hscalar
  have hsum := b9_near_card_sum hSys.1 u v p.R
  change C₁.card+C₂.card ≤ 2*JR p.R (some u.1.toRoute) (some v.1.toRoute) at hsum
  have hcard : C.card ≤ C₁.card+C₂.card := card_union_le _ _
  have hn : C₁.card+C₂.card+C.card ≤ 4*JR p.R (some u.1.toRoute) (some v.1.toRoute) := by omega
  have hl := b9_loss_bound p hComp _ _ hn
  calc
    _ ≤ _ := hb
    _ ≤ ENNReal.ofReal (encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
        ENNReal.ofReal (p.G^(u.selected ∩ v.selected).card) * F.ZS τ U ω :=
      mul_le_mul' (mul_le_mul' hl le_rfl) le_rfl
    _ = _ := by rw [ENNReal.ofReal_mul (by unfold ComparisonData.G; positivity)]; ring

end SFLean.Surgery

module

public import SFLean.Proofs.Surgery.B11_Blocks
public import SFLean.Proofs.Surgery.B11_Routes

@[expose] public section

/-! The conditional equality in Lemma 7.9(3). -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B11
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} (F : Fiber I J P)

theorem zs_matching_congr (σ τ : I ≃ J) (S : Finset I)
    (he : ∀ i ∈ S, σ i = τ i) : F.ZS σ S = F.ZS τ S :=
  lmarginal_congr_measure (fun i hi => congrArg (F.K i) (he i hi)) (F.Φ S)

theorem four_factor (hF : FiberLaws F) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (hd : Disjoint u.selected v.selected)
    (hc : ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ)
    (σ : I ≃ J) (ω : I → P) :
    fourIntegral D F u v σ ω =
      ((F.ZS (ract σ u.perm⁻¹) u.selected ω / F.ZS σ u.selected ω) *
        (F.ZS (ract σ v.perm⁻¹) v.selected ω / F.ZS σ v.selected ω)) *
          F.ZS σ (u.selected ∪ v.selected) ω := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hct := checks_symm F hF _ _ hc
  have hu (τ : I ≃ J) (x y : I → P) (hxy : ∀ i ∉ u.selected ∪ v.selected, x i = y i) :=
    zs_indep_union F τ u.selected v.selected hd hc x y hxy
  have hv (τ : I ≃ J) (x y : I → P) (hxy : ∀ i ∉ u.selected ∪ v.selected, x i = y i) :=
    zs_indep_union F τ v.selected u.selected hd.symm hct x y
      (fun i hi => hxy i (by simpa [union_comm] using hi))
  have hfun : (fun z : I → P => F.Φ (u.selected ∪ v.selected) z *
      (F.ZS (ract σ u.perm⁻¹) u.selected z / F.ZS σ u.selected z) *
      (F.ZS (ract σ v.perm⁻¹) v.selected z / F.ZS σ v.selected z)) =
      fun z => ((F.ZS (ract σ u.perm⁻¹) u.selected z / F.ZS σ u.selected z) *
        (F.ZS (ract σ v.perm⁻¹) v.selected z / F.ZS σ v.selected z)) *
          F.Φ (u.selected ∪ v.selected) z := by
    funext z; ring
  unfold fourIntegral
  rw [hfun, lmarginal_mul_indep (fun x y hxy => by
    rw [hu _ x y hxy, hu σ x y hxy, hv _ x y hxy, hv σ x y hxy])
    (FiberHelpers.measurable_Φ F hF _)]
  rfl

theorem four_cancel (hF : FiberLaws F) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (hd : Disjoint u.selected v.selected)
    (hc : ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ)
    (σ : I ≃ J) (ω : I → P)
    (hSu : 0 < F.ZS σ u.selected ω) (hSv : 0 < F.ZS σ v.selected ω)
    (hFu : F.ZS σ u.selected ω ≠ ⊤) (hFv : F.ZS σ v.selected ω ≠ ⊤) :
    fourIntegral D F u v σ ω =
      F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) (u.selected ∪ v.selected) ω := by
  rw [four_factor F hF u v hd hc σ ω]
  rw [zs_union F hF σ _ _ hd hc ω, zs_union F hF _ _ _ hd hc ω]
  have heS : F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) u.selected =
      F.ZS (ract σ u.perm⁻¹) u.selected := by
    apply zs_matching_congr
    intro i hi
    simp [ract, Equiv.Perm.mul_apply, inv_off v i (disjoint_left.mp hd hi)]
  have heT : F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) v.selected =
      F.ZS (ract σ v.perm⁻¹) v.selected := by
    apply zs_matching_congr
    intro i hi
    have hin : v.perm⁻¹ i ∈ v.selected := by
      by_contra hn
      have he := perm_off v (v.perm⁻¹ i) hn
      have he' : i = v.perm⁻¹ i := by simpa using he
      exact hn (he' ▸ hi)
    change σ (u.perm⁻¹ (v.perm⁻¹ i)) = σ (v.perm⁻¹ i)
    rw [inv_off u _ (disjoint_right.mp hd hin)]
  rw [heS, heT]
  calc
    _ = (F.ZS (ract σ u.perm⁻¹) u.selected ω * F.ZS (ract σ v.perm⁻¹) v.selected ω) *
        (F.ZS σ u.selected ω / F.ZS σ u.selected ω) *
        (F.ZS σ v.selected ω / F.ZS σ v.selected ω) := by
      simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [ENNReal.div_self (ne_of_gt hSu) hFu,
      ENNReal.div_self (ne_of_gt hSv) hFv]; simp

theorem conditional_exact {p : ComparisonData}
    (hI : LemSurgeryInsertionPart1Statement G D F p.ηglob)
    (hM : FiberMeasureStatement F) (hS : System G D F) (hp : MassParameters p)
    (h2 : H2at G D F p.zlo p.zhi) (h3 : H3at G D F p.ηglob)
    {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (hd : Disjoint u.selected v.selected)
    (hc : ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ)
    (σ : I ≃ J) (ω : I → P) (ha : SourceAccessible D u v σ)
    (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
    fourIntegral D F u v σ ω =
      F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) (u.selected ∪ v.selected) ω := by
  have hF := hS.2.2.1
  have hfin := (hM hS.2.2).2.1
  refine four_cancel F hF u v hd hc σ ω ?_ ?_ (hfin _ _ _) (hfin _ _ _)
  · exact zs_positive F hI hS hp h2 h3 σ _ _ hc (source_crossed u σ ha.1) ω hω
  · apply zs_positive F hI hS hp h2 h3 σ v.selected u.selected
      (checks_symm F hF _ _ hc) (source_crossed v σ ha.2) ω
    simpa [union_comm] using hω

end SFLean.Surgery.B11

module

public import SFLean.Proofs.Surgery.B7_Likelihood

@[expose] public section

/-! Theorem 7.14, Step 1: the individual second moment and L² membership. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B7
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

lemma comparison_g_ge_one (p : ComparisonData) (hp : MassParameters p) : 1 ≤ p.G := by
  have hz : (0 : ℝ) < p.zlo := by exact_mod_cast hp.1
  have hzz : (p.zlo : ℝ) ≤ p.zhi := by exact_mod_cast hp.2.1
  have hdiv : 1 ≤ 2 * (p.zhi : ℝ) / p.zlo := (le_div_iff₀ hz).2 (by linarith)
  exact one_le_pow₀ hdiv

lemma selected_card_le {G : CellGeom Cell} (D : RowData I J Cell Grp)
    {a : Grp} (u : LabeledRoute G D a) : u.selected.card ≤ u.1.toRoute.cells.length := by
  exact (List.toFinset_card_le u.2.rows).trans_eq (by simp [Labeling.rows])

lemma density_l2 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) (hOut : OutgoingMassStatement G D RM)
    (hM : FiberMeasureStatement F) (h1 : LemSurgeryReversePart1Statement G D F RM p)
    (h2 : LemSurgeryReversePart2Statement G D F RM p)
    (h4 : FourMatchingsStatement G D F RM p) : DensityL2Statement G D F RM p := by
  intro hGood hComp hBall a u Γ
  haveI : IsProbabilityMeasure F.μE := (hM hGood.1.2.2).1
  have hc := (h2 hGood a u Γ).1
  have hfinite := incoming_finite_ae G D F RM p hOut hM h1 h2 hGood u Γ
  have hmean : F.mean (fun σ _ => u.R RM (ract σ u.perm) Γ *
      u.R RM (ract σ (conjugate u.perm u.perm)) Γ) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : State I J P, (1 : ℝ≥0∞) ∂F.μE := by
        apply lintegral_mono
        intro x
        exact mul_le_one₀ (rate_le_one G D F RM p hOut hGood u _ Γ) bot_le
          (rate_le_one G D F RM p hOut hGood u _ Γ)
      _ = 1 := by simp
  have hbound : F.ip (incoming D F RM u Γ) (incoming D F RM u Γ) ≤
      ENNReal.ofReal (p.G ^ u.1.toRoute.cells.length *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some u.1.toRoute))) := by
    calc
      _ ≤ _ := h4 hGood hComp hBall a a u u Γ Γ
      _ ≤ ENNReal.ofReal (p.G ^ (u.selected ∩ u.selected).card *
          encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some u.1.toRoute))) * 1 := by
        gcongr
      _ ≤ _ := by
        rw [mul_one, inter_self]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right
        · exact pow_le_pow_right₀ (comparison_g_ge_one p hGood.2.1) (selected_card_le D u)
        · unfold encounterLoss
          exact inv_nonneg.mpr (pow_nonneg (by
            have hη : (p.ηloc : ℝ) ≤ 1 / 2 := by exact_mod_cast hComp.2
            linarith) _)
  have hipfin : F.ip (incoming D F RM u Γ) (incoming D F RM u Γ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  refine ⟨hfinite, ?_, hbound, hipfin⟩
  have hm := hc.ennreal_toReal.aestronglyMeasurable (μ := F.μE)
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm).2
  have heq : (∫⁻ x : State I J P,
      ‖(incoming D F RM u Γ x.matching x.paths).toReal‖ₑ ^ (2 : ℝ≥0∞).toReal ∂F.μE) =
      F.ip (incoming D F RM u Γ) (incoming D F RM u Γ) := by
    apply lintegral_congr_ae
    filter_upwards [hfinite] with x hx
    rw [Real.enorm_toReal hx]
    norm_num [pow_two, ENNReal.rpow_natCast]
  rw [heq]
  exact lt_top_iff_ne_top.mpr hipfin

end SFLean.Surgery.B7

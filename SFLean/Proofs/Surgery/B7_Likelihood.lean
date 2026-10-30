module

public import SFLean.Proofs.Surgery.B7_Normalize
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-! Lemmas 7.6(3) and 7.7, obtained from normalized nonnegative tests. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B7
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]
variable (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData)

lemma sum_rate_le_one (hOut : OutgoingMassStatement G D RM) (hGood : GoodFiber G D F RM p)
    (a : Grp) (τ : I ≃ J) (Γ : Skel) :
    (∑ u : LabeledRoute G D a, u.R RM τ Γ) ≤ 1 := by
  rw [hOut hGood.1.2.1 hGood.2.2.2 a τ Γ]
  split <;> simp

lemma rate_le_one (hOut : OutgoingMassStatement G D RM) (hGood : GoodFiber G D F RM p)
    {a : Grp} (u : LabeledRoute G D a) (τ : I ≃ J) (Γ : Skel) : u.R RM τ Γ ≤ 1 :=
  (Finset.single_le_sum (fun _ _ => bot_le) (mem_univ u)).trans
    (sum_rate_le_one G D F RM p hOut hGood a τ Γ)

lemma qact_one_ae (hM : FiberMeasureStatement F)
    (h1 : LemSurgeryReversePart1Statement G D F RM p) (hGood : GoodFiber G D F RM p)
    {a : Grp} (u : LabeledRoute G D a) (Γ : Skel) :
    ∀ᵐ x ∂F.μE, F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) (fun _ _ => 1)
      x.matching x.paths = u.R RM x.matching Γ := by
  filter_upwards [(hM hGood.1.2.2).2.2.2.1] with x hx
  by_cases hr : u.R RM x.matching Γ = 0
  · simp [Fiber.qAct, hr]
  · exact (h1 hGood a u Γ x.matching x.paths (pos_iff_ne_zero.mpr hr) hx).2.2.2.2

lemma qact_matching (hF : FiberLaws F) {a : Grp} (u : LabeledRoute G D a)
    (Γ : Skel) (f : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J) (ω : I → P) :
    F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) (fun τ _ => f τ) σ ω =
      F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) (fun _ _ => 1) σ ω *
        f (ract σ u.perm) := by
  have hm : lmarginal (fun i => F.K i (ract σ u.perm i)) u.selected
      (fun z => F.Φ u.selected z * f (ract σ u.perm)) ω =
        f (ract σ u.perm) * F.ZS (ract σ u.perm) u.selected ω := by
    simp_rw [mul_comm (F.Φ u.selected _)]
    exact marginal_mul_indep (fun _ _ _ => rfl) (measurable_phi F hF _) ω
  simp only [Fiber.qAct, hm, mul_one, div_eq_mul_inv, Fiber.ZS]
  ring

lemma easy (hM : FiberMeasureStatement F)
    (h1 : LemSurgeryReversePart1Statement G D F RM p)
    (h2 : LemSurgeryReversePart2Statement G D F RM p) : LemSurgeryEasyStatement G D F RM p := by
  intro hGood a b u v Γ Γ'
  have hi (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) (Γ Γ' : Skel) :
      F.ip (incoming D F RM u Γ) (outgoing D RM v Γ') =
        F.mean (fun σ _ => u.R RM σ Γ * v.R RM (ract σ u.perm) Γ') := by
    rw [Fiber.ip, ← (h2 hGood a u Γ).2.2 (outgoing D RM v Γ')
      (fun _ => measurable_const)]
    apply lintegral_congr_ae
    filter_upwards [qact_one_ae G D F RM p hM h1 hGood u Γ] with x hx
    unfold outgoing
    rw [qact_matching G D F RM hGood.1.2.2.1 u Γ (fun τ => v.R RM τ Γ') _ _, hx]
  refine ⟨hi a b u v Γ Γ', ?_, rfl⟩
  simpa only [Fiber.ip, mul_comm] using hi b a v u Γ' Γ

lemma mean_incoming_le_one (hOut : OutgoingMassStatement G D RM)
    (hM : FiberMeasureStatement F) (h1 : LemSurgeryReversePart1Statement G D F RM p)
    (h2 : LemSurgeryReversePart2Statement G D F RM p) (hGood : GoodFiber G D F RM p)
    {a : Grp} (u : LabeledRoute G D a) (Γ : Skel) :
    F.mean (incoming D F RM u Γ) ≤ 1 := by
  haveI : IsProbabilityMeasure F.μE := (hM hGood.1.2.2).1
  have he : F.mean (incoming D F RM u Γ) = F.mean (fun σ _ => u.R RM σ Γ) := by
    have hr := (h2 hGood a u Γ).2.2 (fun _ _ => 1) (fun _ => measurable_const)
    simp only [mul_one] at hr
    rw [← hr]
    exact lintegral_congr_ae (qact_one_ae G D F RM p hM h1 hGood u Γ)
  rw [he]
  calc
    _ ≤ ∫⁻ _ : State I J P, (1 : ℝ≥0∞) ∂F.μE :=
      lintegral_mono (fun x => rate_le_one G D F RM p hOut hGood u x.matching Γ)
    _ = 1 := by simp

lemma incoming_finite_ae (hOut : OutgoingMassStatement G D RM)
    (hM : FiberMeasureStatement F) (h1 : LemSurgeryReversePart1Statement G D F RM p)
    (h2 : LemSurgeryReversePart2Statement G D F RM p) (hGood : GoodFiber G D F RM p)
    {a : Grp} (u : LabeledRoute G D a) (Γ : Skel) :
    ∀ᵐ x ∂F.μE, incoming D F RM u Γ x.matching x.paths ≠ ⊤ := by
  have hm := (h2 hGood a u Γ).1
  have hfin : F.mean (incoming D F RM u Γ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (mean_incoming_le_one G D F RM p hOut hM h1 h2 hGood u Γ)
  filter_upwards [ae_lt_top hm hfin] with x hx using hx.ne

lemma reverse_part3 (hOut : OutgoingMassStatement G D RM) (hM : FiberMeasureStatement F)
    (h1 : LemSurgeryReversePart1Statement G D F RM p)
    (h2 : LemSurgeryReversePart2Statement G D F RM p) :
    LemSurgeryReversePart3Statement G D F RM p := by
  intro hGood a Γ
  have hc (u : LabeledRoute G D a) := (h2 hGood a u Γ).1
  have hr (u : LabeledRoute G D a) :
      Measurable (fun x : State I J P => u.R RM x.matching Γ) :=
    measurable_state (f := fun τ _ => u.R RM τ Γ) (fun _ => measurable_const)
  refine ⟨?_, ?_, ?_⟩
  · exact measurable_const.add (Finset.measurable_sum _ fun u _ =>
      (hc u).ennreal_toReal.sub (hr u).ennreal_toReal)
  · have hall : ∀ᵐ x ∂F.μE, ∀ u : LabeledRoute G D a,
        incoming D F RM u Γ x.matching x.paths ≠ ⊤ :=
      ae_all_iff.mpr (fun u => incoming_finite_ae G D F RM p hOut hM h1 h2 hGood u Γ)
    filter_upwards [hall] with x hx
    have hs := sum_rate_le_one G D F RM p hOut hGood a x.matching Γ
    have hsf : (∑ u : LabeledRoute G D a, u.R RM x.matching Γ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hs
    have hcf : (∑ u : LabeledRoute G D a, incoming D F RM u Γ x.matching x.paths) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun u _ => hx u)
    have hsub : (1 - ∑ u : LabeledRoute G D a, u.R RM x.matching Γ) ≠ (⊤ : ℝ≥0∞) :=
      ne_top_of_le_ne_top (by simp) tsub_le_self
    have hfin : likelihoodENN G D F RM a Γ x.matching x.paths ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hsub, hcf⟩
    refine ⟨hfin, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    unfold likelihoodENN likelihood
    rw [ENNReal.toReal_add hsub hcf, ENNReal.toReal_sub_of_le hs (by simp),
      ENNReal.toReal_sum (fun u _ => hx u),
      ENNReal.toReal_sum (fun u _ => ne_top_of_le_ne_top (by simp)
        (rate_le_one G D F RM p hOut hGood u x.matching Γ)), Finset.sum_sub_distrib]
    simp only [ENNReal.toReal_one]
    ring
  · intro f hf
    have hq (u : LabeledRoute G D a) :
        Measurable (fun x : State I J P =>
          F.qAct u.selected u.perm (fun τ => u.R RM τ Γ) f x.matching x.paths) :=
      measurable_state (measurable_qact F hGood.1.2.2.1 _ _ _ hf)
    have hbase : Measurable (fun x : State I J P =>
        (1 - ∑ u : LabeledRoute G D a, u.R RM x.matching Γ) * f x.matching x.paths) :=
      (measurable_const.sub (Finset.measurable_sum _ fun u _ => hr u)).mul (measurable_state hf)
    unfold Fiber.mean completedAct likelihoodENN
    simp_rw [add_mul, Finset.sum_mul]
    rw [lintegral_add_left hbase, lintegral_add_left hbase,
      lintegral_finsetSum _ (fun u _ => hq u),
      lintegral_finsetSum (f := fun u (x : State I J P) =>
        incoming D F RM u Γ x.matching x.paths * f x.matching x.paths)
        _ (fun u _ => (hc u).mul (measurable_state hf))]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    exact (h2 hGood a u Γ).2.2 f hf

end SFLean.Surgery.B7

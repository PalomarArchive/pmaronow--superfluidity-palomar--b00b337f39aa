module

public import SFLean.Full.Surgery.FubiniNodes
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW008
open SFLean.SkeletonB SFLean.Full.Surgery

theorem L2MajorantStatement_holds (S : SurgeryModel) : L2MajorantStatement S := by
  intro hm a b hma hmb hfa hfb ha hb
  have : IsProbabilityMeasure S.μ := hm.2.2.2.2.2.2.1
  have ha' : MemLp (fun x => (S.groupDensity a x).toReal + 1) 2 S.μ :=
    ha.add (memLp_const (1 : ℝ))
  have hb' : MemLp (fun x => (S.groupDensity b x).toReal + 1) 2 S.μ :=
    hb.add (memLp_const (1 : ℝ))
  have hi : Integrable (fun x =>
      ((S.groupDensity a x).toReal + 1) * ((S.groupDensity b x).toReal + 1)) S.μ :=
    ha'.integrable_mul hb'
  have hfin : ∀ᵐ x ∂S.μ,
      (S.groupDensity a x + 1) * (S.groupDensity b x + 1) ≠ ⊤ := by
    filter_upwards [hfa, hfb] with x hax hbx
    exact ENNReal.mul_ne_top (by simpa using hax) (by simpa using hbx)
  apply lt_top_iff_ne_top.mpr
  apply (integrable_toReal_iff ((hma.add measurable_const).mul
    (hmb.add measurable_const)).aemeasurable hfin).mp
  apply hi.congr
  filter_upwards [hfa, hfb] with x hax hbx
  simp [ENNReal.toReal_mul, ENNReal.toReal_add hax ENNReal.one_ne_top,
    ENNReal.toReal_add hbx ENNReal.one_ne_top]

lemma centered_factor_bound (u : ℝ≥0∞) :
    ENNReal.ofReal |u.toReal - 1| ≤ u + 1 := by
  calc
    ENNReal.ofReal |u.toReal - 1| ≤ ENNReal.ofReal (u.toReal + 1) := by
      apply ENNReal.ofReal_le_ofReal
      exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := u)], by linarith⟩
    _ = ENNReal.ofReal u.toReal + 1 := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num)]
      simp
    _ ≤ u + 1 := add_le_add ENNReal.ofReal_toReal_le le_rfl

lemma centered_product_bound (u v : ℝ≥0∞) :
    ENNReal.ofReal ‖(u.toReal - 1) * (v.toReal - 1)‖ ≤ (u + 1) * (v + 1) := by
  calc
    ENNReal.ofReal ‖(u.toReal - 1) * (v.toReal - 1)‖ =
        ENNReal.ofReal |u.toReal - 1| * ENNReal.ofReal |v.toReal - 1| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ (u + 1) * (v + 1) := mul_le_mul' (centered_factor_bound u) (centered_factor_bound v)

theorem CenteredAbsoluteStatement_holds (S : SurgeryModel) : CenteredAbsoluteStatement S := by
  intro _ _ a b hma hmb hf
  have hma' : Measurable (fun z : (S.Exp × (S.Skel × S.Skel)) × S.X =>
      S.likelihood a z.1.2.1 z.2) :=
    hma.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have hmb' : Measurable (fun z : (S.Exp × (S.Skel × S.Skel)) × S.X =>
      S.likelihood b z.1.2.2 z.2) :=
    hmb.comp (measurable_fst.snd.snd.prodMk measurable_snd)
  have hm : Measurable (fullCentered S a b) :=
    (hma'.ennreal_toReal.sub measurable_const).mul (hmb'.ennreal_toReal.sub measurable_const)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono fun z => ?_) hf
  exact centered_product_bound (S.likelihood a z.1.2.1 z.2) (S.likelihood b z.1.2.2 z.2)

theorem CenteredAverageStatement_holds (S : SurgeryModel) : CenteredAverageStatement S := by
  intro _ hprob a hm hf
  have : IsProbabilityMeasure S.skelLaw := hprob
  filter_upwards [hf] with x hx
  have hmx : Measurable (fun Γ => S.likelihood a Γ x) := hm.of_uncurry_right
  have hi : Integrable (fun Γ => (S.likelihood a Γ x).toReal) S.skelLaw :=
    integrable_toReal_of_lintegral_ne_top hmx.aemeasurable hx
  refine ⟨hi.sub (integrable_const 1), ?_⟩
  rw [integral_sub hi (integrable_const 1),
    integral_toReal hmx.aemeasurable (ae_lt_top hmx hx)]
  simp [SurgeryModel.groupDensity]

end SFLean.Full.W.SGW008

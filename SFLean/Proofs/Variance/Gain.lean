module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Lemma 5.2: centered gain and accepted increments

Source: `04-variance.tex:30–33,47–53`, Lemma 5.2 (`eq:var-gain`).
The node dependencies are explicit; no further hypotheses are imposed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- The centered identity follows from product integrability and density normalization. -/
theorem general_gain_of_cauchy_schwarz (hCS : CauchySchwarzStatement) :
    GeneralGainStatement := by
  intro X _ μ _ Q _ O hac hO hL
  let L : X → ℝ := fun x => ((Q ∘ₘ μ).rnDeriv μ x).toReal
  have hOμ : Integrable O μ := hO.integrable (by norm_num)
  have hLμ : Integrable L μ := hL.integrable (by norm_num)
  have hLO : Integrable (fun x => L x * O x) μ := (hCS μ L O hL hO).1
  have hOQ : Integrable O (Q ∘ₘ μ) :=
    (integrable_toReal_rnDeriv_mul_iff hac).mp hLO
  have hLm : MemLp (fun x => L x - 1) 2 μ := hL.sub (memLp_const (1 : ℝ))
  have hOm : MemLp (fun x => O x - ∫ y, O y ∂μ) 2 μ :=
    hO.sub (memLp_const _)
  have hcenter := (hCS μ _ _ hOm hLm).1
  have hprod := (hCS μ _ _ hO hLm).1
  have hLmμ : Integrable (fun x => L x - 1) μ := hLm.integrable (by norm_num)
  have hnorm : (∫ x, L x - 1 ∂μ) = 0 := by
    rw [integral_sub hLμ (integrable_const (1 : ℝ))]
    simp [L, Measure.integral_toReal_rnDeriv hac]
  refine ⟨hOμ, hOQ, hcenter, ?_⟩
  have huncentered : meanGain μ Q O = ∫ x, O x * (L x - 1) ∂μ := by
    unfold meanGain
    rw [show (fun x => O x * (L x - 1)) = (fun x => L x * O x - O x) by
      funext x; ring]
    rw [integral_sub hLO hOμ, integral_toReal_rnDeriv_mul hac]
  rw [huncentered]
  change (∫ x, O x * (L x - 1) ∂μ) =
    ∫ x, (O x - ∫ y, O y ∂μ) * (L x - 1) ∂μ
  rw [show (fun x => (O x - ∫ y, O y ∂μ) * (L x - 1)) =
      (fun x => O x * (L x - 1) - (∫ y, O y ∂μ) * (L x - 1)) by
    funext x; ring]
  rw [integral_sub hprod (hLmμ.const_mul _), integral_const_mul, hnorm]
  ring

/-- The first marginal weights the source law by the outgoing mass. -/
lemma gain_fst_marginal {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (q : Kernel X X) [IsSFiniteKernel q] :
    (μ ⊗ₘ q).map Prod.fst = μ.withDensity (outMass q) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext x; simp,
    Measure.compProd_apply_prod hs MeasurableSet.univ, withDensity_apply _ hs]
  rfl

/-- Subprobability bounds transfer source integrability to the accepted joint law. -/
lemma gain_integrable_fst {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (q : Kernel X X) [IsSFiniteKernel q] (hq : IsSubProbKernel q)
    (O : X → ℝ) (hO : Integrable O μ) :
    Integrable (fun z : X × X => O z.1) (μ ⊗ₘ q) := by
  have hle : (μ ⊗ₘ q).map Prod.fst ≤ μ := by
    rw [gain_fst_marginal]
    calc
      μ.withDensity (outMass q) ≤ μ.withDensity 1 :=
        withDensity_mono (Filter.Eventually.of_forall hq)
      _ = μ := withDensity_one
  exact (hO.mono_measure hle).comp_measurable measurable_fst

/-- Completion preserves the accepted increment, with joint-law integrability. -/
theorem completion_gain_of_general (h0 : KernelBasicsStatement)
    (hcomp : IntegralCompStatement) (hgeneral : GeneralGainStatement) :
    CompletionGainStatement := by
  intro X _ μ _ q hq hac O hO hL
  have : IsFiniteKernel q := (h0.2 μ q hq).1
  have : IsMarkovKernel (completion q) := h0.1 q hq
  have hdecomp := (h0.2 μ q hq).2
  have hQac : completion q ∘ₘ μ ≪ μ := by
    rw [hdecomp]
    exact hac.add_left (withDensity_absolutelyContinuous _ _)
  have hgain := hgeneral μ (completion q) O hQac hO hL
  have hsum : Integrable O (q ∘ₘ μ + μ.withDensity (fun x => 1 - outMass q x)) := by
    rw [← hdecomp]
    exact hgain.2.1
  have hOq := hsum.left_of_add_measure
  have hOR := hsum.right_of_add_measure
  have hsnd : Integrable (fun z : X × X => O z.2) (μ ⊗ₘ q) :=
    (Measure.integrable_compProd_snd_iff hOq.aestronglyMeasurable).mpr hOq
  have hfst := gain_integrable_fst μ q hq O hgain.1
  have hmass : Integrable (fun x => O x * (outMass q x).toReal) μ := by
    have hwd : Integrable O (μ.withDensity (outMass q)) := by
      have hle : μ.withDensity (outMass q) ≤ μ := by
        calc
          μ.withDensity (outMass q) ≤ μ.withDensity 1 :=
            withDensity_mono (Filter.Eventually.of_forall hq)
          _ = μ := withDensity_one
      exact hgain.1.mono_measure hle
    exact (integrable_withDensity_iff (q.measurable_coe MeasurableSet.univ)
      (Filter.Eventually.of_forall fun x => (hq x).trans_lt ENNReal.one_lt_top)).mp hwd
  have hsnd_eq : (∫ z, O z.2 ∂(μ ⊗ₘ q)) = ∫ x, O x ∂(q ∘ₘ μ) := by
    rw [Measure.integral_compProd hsnd]
    exact (hcomp μ q O hOq).2.2.symm
  have hfst_eq : (∫ z, O z.1 ∂(μ ⊗ₘ q)) =
      ∫ x, O x * (outMass q x).toReal ∂μ := by
    rw [Measure.integral_compProd hfst]
    simp only [integral_const, smul_eq_mul, measureReal_def, outMass, mul_comm]
  have hreject : (∫ x, O x ∂(μ.withDensity (fun x => 1 - outMass q x))) =
      (∫ x, O x ∂μ) - ∫ x, O x * (outMass q x).toReal ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun x => 1 - outMass q x)
      (measurable_const.sub (q.measurable_coe MeasurableSet.univ))
      (Filter.Eventually.of_forall fun x =>
        (tsub_le_self : 1 - outMass q x ≤ 1).trans_lt ENNReal.one_lt_top)]
    calc
      (∫ x, (1 - outMass q x).toReal • O x ∂μ) =
          ∫ x, O x - O x * (outMass q x).toReal ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hqx : outMass q x ≤ 1 := hq x
        rw [ENNReal.toReal_sub_of_le hqx ENNReal.one_ne_top,
          ENNReal.toReal_one, smul_eq_mul]
        ring
      _ = _ := integral_sub hgain.1 hmass
  refine ⟨hsnd.sub hfst, ?_⟩
  unfold meanGain
  rw [hdecomp, integral_add_measure hOq hOR, hreject,
    integral_sub hsnd hfst, hsnd_eq, hfst_eq]
  ring

/-- N3: the general centered gain and the completion's accepted-increment formula. -/
theorem node_gain : NodeGainStatement := by
  intro h0 _hchi hcomp hCS
  have hgeneral : GeneralGainStatement := general_gain_of_cauchy_schwarz hCS
  exact ⟨hgeneral, completion_gain_of_general h0 hcomp hgeneral⟩

end SFLean.Variance

module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Conditional orthogonality for Lemma 5.5

Source: `04-variance.tex:139–143` (`lem:var-slabs`).
The kernel-form joint laws give zero integrals against functions of the cuts
and another piece, or of the cuts and the remainder.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {Ω CSpace F T : Type} [MeasurableSpace Ω] [MeasurableSpace CSpace]
  [MeasurableSpace F] [MeasurableSpace T]

/-- The supplied conditional mean is measurable on the cut space. -/
lemma measurable_conditionalMean (ν : Kernel CSpace F) [IsMarkovKernel ν]
    (O : CSpace × F → ℝ) (hO : Measurable O) :
    Measurable (conditionalMean ν O) :=
  hO.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- Centering in a conditional fibre annihilates an integrable product with
a function of the cuts and an independent coordinate. -/
lemma integral_centered_mul_of_joint_law (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Ω → CSpace) (S : Ω → F) (U : Ω → T)
    (hC : Measurable C) (hS : Measurable S) (hU : Measurable U)
    (ν : Kernel CSpace F) [IsMarkovKernel ν]
    (O : CSpace × F → ℝ) (W : CSpace × T → ℝ)
    (hO : Measurable O) (hW : Measurable W)
    (hlaw : P.map (fun ω => ((C ω, U ω), S ω)) =
      P.map (fun ω => (C ω, U ω)) ⊗ₘ ν.prodMkRight T)
    (hfibre : ∀ᵐ c ∂P.map C, Integrable (fun s => O (c, s)) (ν c))
    (hprod : Integrable (fun ω =>
      (O (C ω, S ω) - conditionalMean ν O (C ω)) * W (C ω, U ω)) P) :
    (∫ ω, (O (C ω, S ω) - conditionalMean ν O (C ω)) * W (C ω, U ω) ∂P) = 0 := by
  let f : (CSpace × T) × F → ℝ := fun z =>
    (O (z.1.1, z.2) - conditionalMean ν O z.1.1) * W z.1
  have hf : Measurable f :=
    ((hO.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      ((measurable_conditionalMean ν O hO).comp measurable_fst.fst)).mul
      (hW.comp measurable_fst)
  have hCU : Measurable (fun ω => (C ω, U ω)) := hC.prodMk hU
  have hJ : Measurable (fun ω => ((C ω, U ω), S ω)) := hCU.prodMk hS
  have hfmap : Integrable f (P.map (fun ω => ((C ω, U ω), S ω))) :=
    (integrable_map_measure hf.aestronglyMeasurable hJ.aemeasurable).2 hprod
  have hfj : Integrable f (P.map (fun ω => (C ω, U ω)) ⊗ₘ ν.prodMkRight T) := by
    rw [← hlaw]
    exact hfmap
  have hbase : ∀ᵐ ct ∂P.map (fun ω => (C ω, U ω)),
      Integrable (fun s => O (ct.1, s)) (ν ct.1) := by
    apply ae_of_ae_map (p := fun c => Integrable (fun s => O (c, s)) (ν c))
      (μ := P.map (fun ω => (C ω, U ω))) measurable_fst.aemeasurable
    simpa only [Measure.map_map measurable_fst hCU, Function.comp_def] using hfibre
  calc
    _ = ∫ z, f z ∂P.map (fun ω => ((C ω, U ω), S ω)) :=
      (integral_map hJ.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ ct, ∫ s, f (ct, s) ∂ν ct.1 ∂P.map (fun ω => (C ω, U ω)) := by
      rw [hlaw, Measure.integral_compProd hfj]
      rfl
    _ = ∫ _ct, (0 : ℝ) ∂P.map (fun ω => (C ω, U ω)) := by
      apply integral_congr_ae
      filter_upwards [hbase] with ct hct
      change (∫ s, (O (ct.1, s) - conditionalMean ν O ct.1) * W ct ∂ν ct.1) = 0
      rw [integral_mul_const, integral_sub hct (integrable_const _)]
      simp [conditionalMean]
    _ = 0 := integral_zero _ _

/-- N11: residuals are orthogonal to distinct residuals and the remaining term. -/
theorem node_conditional_orthogonality : NodeConditionalOrthogonalityStatement := by
  intro hm Ω CSpace RSpace _ _ _ m E _ A hr hl hp
  have : IsProbabilityMeasure A.P := hr.1
  have (j : Fin m) : IsMarkovKernel (A.ν j) := hr.2.2.2.2.1 j
  rcases hm A hr hl with ⟨_hobs, hrem, hpieces⟩
  have hmean (j : Fin m) : Measurable (conditionalMean (A.ν j) (A.O j)) :=
    measurable_conditionalMean (A.ν j) (A.O j) (hr.2.2.2.2.2.2.1 j)
  constructor
  · intro j k hjk
    have hint : Integrable (fun ω => pieceResidual A j ω * pieceResidual A k ω) A.P :=
      (hpieces j).2.1.integrable_mul (hpieces k).2.1
    refine ⟨hint, ?_⟩
    exact integral_centered_mul_of_joint_law A.P A.C (A.S j) (A.S k)
      hr.2.1 (hr.2.2.1 j) (hr.2.2.1 k) (A.ν j) (A.O j)
      (fun z => A.O k z - conditionalMean (A.ν k) (A.O k) z.1)
      (hr.2.2.2.2.2.2.1 j) ((hr.2.2.2.2.2.2.1 k).sub ((hmean k).comp measurable_fst))
      (hp.1 j k hjk) (hpieces j).2.2.1 hint
  · intro j
    have hint : Integrable (fun ω => pieceResidual A j ω * residualRemainder A ω) A.P :=
      (hpieces j).2.1.integrable_mul hrem
    refine ⟨hint, ?_⟩
    exact integral_centered_mul_of_joint_law A.P A.C (A.S j) A.R
      hr.2.1 (hr.2.2.1 j) hr.2.2.2.1 (A.ν j) (A.O j)
      (fun z => (∑ k, conditionalMean (A.ν k) (A.O k) z.1) + A.OR z -
        ∫ ω, slabObservable A ω ∂A.P)
      (hr.2.2.2.2.2.2.1 j)
      (((Finset.measurable_sum _ (fun k _ => (hmean k).comp measurable_fst)).add
        hr.2.2.2.2.2.2.2).sub measurable_const)
      (hp.2 j) (hpieces j).2.2.1 hint

end SFLean.Variance

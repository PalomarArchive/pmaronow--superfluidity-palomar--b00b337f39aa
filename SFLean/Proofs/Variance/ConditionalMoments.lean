module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Conditional moments in Lemma 5.5

Source: `04-variance.tex:138–146` (`lem:var-slabs`).
The conditional laws are supplied by the frozen joint-law identities.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {C F : Type} [MeasurableSpace C] [MeasurableSpace F]

/-- An integrable joint observable has an integrable fibre integral. -/
lemma integrable_fiber_integral (ρ : Measure C) [SigmaFinite ρ]
    (ν : Kernel C F) [IsSFiniteKernel ν] (f : C × F → ℝ)
    (hf : Integrable f (ρ ⊗ₘ ν)) :
    Integrable (fun c => ∫ s, f (c, s) ∂(ν c)) ρ := by
  simpa [Measure.compProd] using hf.integral_compProd

/-- Averaging a square-integrable observable over a probability kernel preserves L². -/
lemma conditional_mean_memLp (ρ : Measure C) [IsProbabilityMeasure ρ]
    (ν : Kernel C F) [IsMarkovKernel ν] (O : C × F → ℝ)
    (hO : Measurable O) (hO2 : MemLp O 2 (ρ ⊗ₘ ν)) :
    MemLp (conditionalMean ν O) 2 ρ := by
  have hm : Measurable (conditionalMean ν O) :=
    hO.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hs := hO2.integrable_sq
  have ha := (Measure.integrable_compProd_iff hs.aestronglyMeasurable).1 hs
  have hi : Integrable (fun c => ∫ s, O (c, s) ^ 2 ∂(ν c)) ρ :=
    integrable_fiber_integral ρ ν _ hs
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  apply hi.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun c => sq_nonneg _)
  filter_upwards [ha.1] with c hc
  have hOc : MemLp (fun s => O (c, s)) 2 (ν c) :=
    (memLp_two_iff_integrable_sq
      (hO.comp measurable_prodMk_left).aestronglyMeasurable).2 hc
  have hv := variance_nonneg (fun s => O (c, s)) (ν c)
  rw [variance_eq_sub hOc] at hv
  exact sub_nonneg.mp hv

/-- N10: all conditional-mean and residual-moment conclusions of the frozen contract. -/
theorem node_conditional_moments : NodeConditionalMomentsStatement := by
  intro _hcomp Ω CSpace RSpace _ _ _ m E _ A hreg hL2
  rcases hreg with ⟨hP, hC, hS, _hR, hν, hlaw, hO, _hOR⟩
  let : IsProbabilityMeasure A.P := hP
  let : ∀ j, IsMarkovKernel (A.ν j) := hν
  have hpair (j : Fin m) : Measurable (fun ω => (A.C ω, A.S j ω)) :=
    hC.prodMk (hS j)
  have hjoint (j : Fin m) : MemLp (A.O j) 2 (A.P.map A.C ⊗ₘ A.ν j) := by
    rw [← hlaw j]
    exact (memLp_map_measure_iff (hO j).aestronglyMeasurable
      (hpair j).aemeasurable).2 (hL2.1 j)
  have hm (j : Fin m) : Measurable (conditionalMean (A.ν j) (A.O j)) :=
    (hO j).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hmeanBase (j : Fin m) :
      MemLp (conditionalMean (A.ν j) (A.O j)) 2 (A.P.map A.C) :=
    conditional_mean_memLp _ _ _ (hO j) (hjoint j)
  have hmean (j : Fin m) :
      MemLp (fun ω => conditionalMean (A.ν j) (A.O j) (A.C ω)) 2 A.P :=
    (hmeanBase j).comp_of_map hC.aemeasurable
  have htotal : MemLp (slabObservable A) 2 A.P := by
    have hsum := memLp_finsetSum Finset.univ (fun j _ => hL2.1 j)
    exact hsum.add hL2.2
  have hrem : MemLp (residualRemainder A) 2 A.P := by
    have hsum := memLp_finsetSum Finset.univ (fun j _ => hmean j)
    exact (hsum.add hL2.2).sub (memLp_const (∫ ω, slabObservable A ω ∂A.P))
  refine ⟨htotal, hrem, fun j => ?_⟩
  have hres : MemLp (pieceResidual A j) 2 A.P := (hL2.1 j).sub (hmean j)
  have hmeanJoint : MemLp
      (fun z : CSpace × E j => conditionalMean (A.ν j) (A.O j) z.1) 2
      (A.P.map A.C ⊗ₘ A.ν j) :=
    (hmeanBase j).comp_measurePreserving
      (⟨measurable_fst, Measure.fst_compProd _ _⟩ :
        MeasurePreserving Prod.fst (A.P.map A.C ⊗ₘ A.ν j) (A.P.map A.C))
  have hresJoint := (hjoint j).sub hmeanJoint
  have hrm : Measurable
      (fun z : CSpace × E j => A.O j z - conditionalMean (A.ν j) (A.O j) z.1) :=
    (hO j).sub ((hm j).comp measurable_fst)
  have hfiber : ∀ᵐ c ∂(A.P.map A.C), Integrable (fun s => A.O j (c, s)) (A.ν j c) :=
    ((Measure.integrable_compProd_iff
      ((hjoint j).integrable one_le_two).aestronglyMeasurable).1
      ((hjoint j).integrable one_le_two)).1
  have hvarInt : Integrable
      (fun c => ∫ s, (A.O j (c, s) - conditionalMean (A.ν j) (A.O j) c) ^ 2
        ∂(A.ν j c)) (A.P.map A.C) :=
    integrable_fiber_integral _ _ _ hresJoint.integrable_sq
  have hzero : (∫ ω, pieceResidual A j ω ∂A.P) = 0 := by
    calc
      (∫ ω, pieceResidual A j ω ∂A.P) =
          ∫ z, (A.O j z - conditionalMean (A.ν j) (A.O j) z.1)
            ∂(A.P.map A.C ⊗ₘ A.ν j) := by
        rw [← hlaw j]
        exact (integral_map (hpair j).aemeasurable hrm.aestronglyMeasurable).symm
      _ = ∫ c, ∫ s, (A.O j (c, s) - conditionalMean (A.ν j) (A.O j) c)
          ∂(A.ν j c) ∂(A.P.map A.C) :=
        Measure.integral_compProd (hresJoint.integrable one_le_two)
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hfiber] with c hc
        rw [integral_sub hc (integrable_const _)]
        simp [conditionalMean]
  have hsecond : (∫ ω, pieceResidual A j ω ^ 2 ∂A.P) =
      expCondVar (A.P.map A.C) (A.ν j) (A.O j) := by
    calc
      (∫ ω, pieceResidual A j ω ^ 2 ∂A.P) =
          ∫ z, (A.O j z - conditionalMean (A.ν j) (A.O j) z.1) ^ 2
            ∂(A.P.map A.C ⊗ₘ A.ν j) := by
        rw [← hlaw j]
        exact (integral_map (hpair j).aemeasurable
          (hrm.pow_const 2).aestronglyMeasurable).symm
      _ = expCondVar (A.P.map A.C) (A.ν j) (A.O j) :=
        Measure.integral_compProd hresJoint.integrable_sq
  refine ⟨hmean j, hres, hfiber, hres.integrable_sq, hvarInt, hzero, hsecond, ?_⟩
  exact integral_nonneg fun c => integral_nonneg fun s => sq_nonneg _

end SFLean.Variance

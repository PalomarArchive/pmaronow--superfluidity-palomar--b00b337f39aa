module

public import SFLean.W.LNX042.Matching

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX042
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_Xi (p : Parameters) : Measurable (Xi p) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_matchingRaw p)

theorem measurable_conditionalLaw (p : Parameters) : Measurable (conditionalLaw p) := by
  have hgood : MeasurableSet {E : Exposed p | Xi p E ≠ 0 ∧ Xi p E ≠ ⊤} :=
    ((measurableSet_eq_fun (measurable_Xi p) measurable_const).compl).inter
      ((measurableSet_eq_fun (measurable_Xi p) measurable_const).compl)
  have hn : Measurable (fun E => SFLean.Full.NCRI.normalize (matchingRaw p E)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [SFLean.Full.NCRI.normalize, Measure.smul_apply, smul_eq_mul]
    exact (measurable_Xi p).inv.mul
      ((Measure.measurable_coe hA).comp (measurable_matchingRaw p))
  exact hn.ite hgood measurable_const

theorem probability_conditionalLaw (p : Parameters) (E : Exposed p) :
    IsProbabilityMeasure (conditionalLaw p E) := by
  by_cases h : Xi p E ≠ 0 ∧ Xi p E ≠ ⊤
  · rw [conditionalLaw, if_pos h]
    apply isProbabilityMeasure_iff.mpr
    simp only [SFLean.Full.NCRI.normalize, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1 h.2
  · rw [conditionalLaw, if_neg h]
    infer_instance

theorem ConditionalKernelStatement_holds :
    SFLean.Full.NCRI.Local.ConditionalKernelStatement := by
  intro p hp
  let κ : ProbabilityTheory.Kernel (Exposed p) (Marked p) :=
    ⟨conditionalLaw p, measurable_conditionalLaw p⟩
  have hex : ∃ η : ProbabilityTheory.Kernel (Exposed p) (Marked p),
      ∀ E, η E = conditionalLaw p E := ⟨κ, fun _ => rfl⟩
  have heq : ∀ E, conditionalKernel p E = conditionalLaw p E := Classical.epsilon_spec hex
  refine ⟨heq, ⟨fun E => ?_⟩⟩
  rw [heq]
  exact probability_conditionalLaw p E

end SFLean.Full.W.LNX042

module

public import SFLean.Full.Torus.Exposure

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LTX024

open SFLean.Full.Torus

theorem conditionalLaw_measurable (p : SlabParams)
    (hraw : ∀ A : Set (Marked p), MeasurableSet A →
      Measurable (fun E => matchingRaw p E A)) :
    Measurable (conditionalLaw p) := by
  have hXi : Measurable (Xi p) := hraw univ MeasurableSet.univ
  have hgood : MeasurableSet {E | Xi p E ≠ 0 ∧ Xi p E ≠ ⊤} :=
    (hXi (measurableSet_singleton 0)).compl.inter
      (hXi (measurableSet_singleton ⊤)).compl
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hnorm : Measurable (fun E => (Xi p E)⁻¹ * matchingRaw p E A) :=
    hXi.inv.mul (hraw A hA)
  have heq : (fun E => conditionalLaw p E A) =
      (fun E => if Xi p E ≠ 0 ∧ Xi p E ≠ ⊤
        then (Xi p E)⁻¹ * matchingRaw p E A
        else Measure.dirac (defaultMarked p) A) := by
    funext E
    unfold conditionalLaw
    split_ifs <;> simp only [Measure.smul_apply, smul_eq_mul]
  rw [heq]
  exact hnorm.ite hgood measurable_const

theorem conditionalLaw_probability (p : SlabParams) (E : Exposed p) :
    IsProbabilityMeasure (conditionalLaw p E) := by
  unfold conditionalLaw
  split_ifs with h
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1 h.2
  · infer_instance

theorem ConditionalKernelStatement_holds :
    SFLean.Full.Torus.ConditionalKernelStatement := by
  intro hraw hhalf hexposed p hs
  have hm := conditionalLaw_measurable p (hraw hhalf hexposed p hs)
  let κ : ProbabilityTheory.Kernel (Exposed p) (Marked p) :=
    ⟨conditionalLaw p, hm⟩
  have hexists : ∃ κ : ProbabilityTheory.Kernel (Exposed p) (Marked p),
      ∀ E, κ E = conditionalLaw p E := ⟨κ, fun _ => rfl⟩
  have hκ : ∀ E, conditionalKernel p E = conditionalLaw p E :=
    Classical.epsilon_spec hexists
  refine ⟨hκ, ⟨fun E => ?_⟩⟩
  rw [hκ E]
  exact conditionalLaw_probability p E

end SFLean.Full.W.LTX024

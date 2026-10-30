module

public import SFLean.Statements.Variance.Nodes

@[expose] public section

/-! Port of L2 Probe 1 and Probe 3: Definition 5.1 and the completion's measure identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance
variable {X : Type} [MeasurableSpace X]

/-- Evaluation of the completion. -/
lemma completion_apply (q : Kernel X X) (x : X) :
    completion q x = q x + (1 - q x Set.univ) • Measure.dirac x := rfl

/-- A subprobability kernel has uniform finite bound one. -/
lemma finiteKernel_of_subprob (q : Kernel X X) (hq : IsSubProbKernel q) : IsFiniteKernel q :=
  ⟨⟨1, ENNReal.one_lt_top, hq⟩⟩

/-- Completion has mass one at every input. -/
lemma completion_markov (q : Kernel X X) (hq : IsSubProbKernel q) :
    IsMarkovKernel (completion q) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [completion_apply, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ x), smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le (hq x)

/-- Outgoing mass is measurable. -/
lemma measurable_outMass (q : Kernel X X) : Measurable (outMass q) :=
  q.measurable_coe MeasurableSet.univ

/-- The image law is the accepted image plus the rejected part of the original law. -/
lemma completion_comp (μ : Measure X) (q : Kernel X X) (hq : IsSubProbKernel q) :
    completion q ∘ₘ μ = q ∘ₘ μ + μ.withDensity (fun x => 1 - outMass q x) := by
  letI : IsFiniteKernel q := finiteKernel_of_subprob q hq
  ext s hs
  rw [Measure.bind_apply hs (completion q).aemeasurable, Measure.add_apply,
    Measure.bind_apply hs q.aemeasurable, withDensity_apply _ hs]
  simp only [completion_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_add_left (q.measurable_coe hs)]
  congr 1
  rw [← lintegral_indicator hs]
  refine lintegral_congr (fun x => ?_)
  by_cases hx : x ∈ s
  · simp [hx, Measure.dirac_apply' _ hs, outMass]
  · simp [hx, Measure.dirac_apply' _ hs]

/-- N0a: complete kernel basics. -/
theorem node_kernel_basics : NodeKernelBasicsStatement := by
  constructor
  · intro X _ q hq
    exact completion_markov q hq
  · intro X _ μ q hq
    exact ⟨finiteKernel_of_subprob q hq, completion_comp μ q hq⟩

end SFLean.Variance

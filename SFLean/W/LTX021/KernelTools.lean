module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX021

theorem measurable_fiber_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : α → Measure β) (hμ : Measurable μ) (hfinite : ∀ a, IsFiniteMeasure (μ a))
    {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable (fun a => μ a (Prod.mk a ⁻¹' S)) :=
  ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := ⟨μ,hμ⟩) hS hfinite

theorem measurable_pi_finite {α ι : Type*} {β : ι → Type*}
    [MeasurableSpace α] [Fintype ι] [∀ i, MeasurableSpace (β i)]
    (μ : α → ∀ i, Measure (β i)) (hμ : ∀ i, Measurable (fun a => μ a i))
    (hfinite : ∀ a i, IsFiniteMeasure (μ a i)) :
    Measurable (fun a => Measure.pi (μ a)) := by
  letI : ∀ a i, IsFiniteMeasure (μ a i) := hfinite
  letI : ∀ a, IsFiniteMeasure (Measure.pi (μ a)) := fun _ => inferInstance
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s,hs,rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (mem_univ i))).comp (hμ i)
  · simp_rw [Measure.pi_univ]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hμ i)

theorem measurable_parametric_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure β) [SFinite μ] {f : α × β → γ} (hf : Measurable f) :
    Measurable (fun a => μ.map (fun b => f (a,b))) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmap (a : α) : μ.map (fun b => f (a,b)) A = μ (Prod.mk a ⁻¹' (f ⁻¹' A)) :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hA
  simp only [hmap]
  exact measurable_measure_prodMk_left (hA.preimage hf)

theorem measurable_smul_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℝ≥0∞} {μ : α → Measure β} (hf : Measurable f) (hμ : Measurable μ) :
    Measurable (fun a => f a • μ a) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hf.mul ((Measure.measurable_coe hA).comp hμ)

end SFLean.Full.W.LTX021

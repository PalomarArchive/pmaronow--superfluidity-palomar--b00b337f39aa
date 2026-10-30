module

public import SFLean.Full.Slabs.Refinements

@[expose] public section

/-! Measurable normalization with the same fixed law on every exceptional fiber. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem slabLaw_probability (G : Gas N X) (s : Duration) (c : Config N X × Config N X) :
    IsProbabilityMeasure (slabLaw G s c) := by
  unfold slabLaw
  split_ifs with hbad
  · infer_instance
  · constructor
    change (kernelMass G s c)⁻¹ * kernelMass G s c = 1
    exact ENNReal.inv_mul_cancel (not_or.mp hbad).1 (not_or.mp hbad).2

theorem slabLaw_measurable (G : Gas N X) (s : Duration) (hraw : Measurable (rawSlab G s)) :
    Measurable (slabLaw G s) := by
  classical
  have hm : Measurable (kernelMass G s) := (Measure.measurable_coe MeasurableSet.univ).comp hraw
  have hbad : MeasurableSet {c | kernelMass G s c = 0 ∨ kernelMass G s c = ⊤} :=
    (hm (measurableSet_singleton 0)).union (hm (measurableSet_singleton ⊤))
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [slabLaw]
  have hgood : Measurable (fun c => (kernelMass G s c)⁻¹ * rawSlab G s c E) :=
    hm.inv.mul ((Measure.measurable_coe hE).comp hraw)
  have heq : (fun c => (if kernelMass G s c = 0 ∨ kernelMass G s c = ⊤ then
      Measure.dirac (defaultSlab G) else (kernelMass G s c)⁻¹ • rawSlab G s c) E) =
      (fun c => if kernelMass G s c = 0 ∨ kernelMass G s c = ⊤ then
        Measure.dirac (defaultSlab G) E else (kernelMass G s c)⁻¹ * rawSlab G s c E) := by
    funext c
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hbad measurable_const hgood

theorem normalize_kernel_node : NormalizeKernelNodeStatement := by
  intro hraw _
  constructor
  · intro N L a hs
    exact ⟨fun s => slabLaw_measurable _ s ((hraw.1 N L a hs).2.2 s).1,
      slabLaw_probability _⟩
  · intro N L a Ω x₀ hs
    exact ⟨fun s => slabLaw_measurable _ s ((hraw.2 N L a Ω x₀ hs).2.2 s).1,
      slabLaw_probability _⟩

theorem probability_of_cut_projection
    (G : Gas N X) (β δ : Duration)
    (hρ : ∫⁻ c, cutDensity G β δ c ∂cutBase G β δ = 1)
    (hπ : (decomposedLaw G β δ).map Prod.fst = cutLaw G β δ) :
    IsProbabilityMeasure (decomposedLaw G β δ) := by
  have hcut : IsProbabilityMeasure (cutLaw G β δ) := by
    constructor
    simpa only [cutLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hρ
  haveI : IsProbabilityMeasure ((decomposedLaw G β δ).map Prod.fst) := hπ.symm ▸ hcut
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

theorem probability_node : ProbabilityNodeStatement := by
  intro hρ hπ
  constructor
  · intro N L a hs β δ hle
    exact probability_of_cut_projection _ β δ (hρ.1 N L a hs β δ hle).2 (hπ.1 N L a hs β δ hle)
  · intro N L a Ω x₀ hs β δ hle
    exact probability_of_cut_projection _ β δ
      (hρ.2 N L a Ω x₀ hs β δ hle).2 (hπ.2 N L a Ω x₀ hs β δ hle)

end SFLean.Full.Slabs

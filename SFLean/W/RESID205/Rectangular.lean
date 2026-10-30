module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.RESID205

/-- A separately closed relation holds on the support of the joint feature distribution. -/
theorem continuous_relation_rectangular
    {A E : Type*} [MeasurableSpace A] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [HereditarilyLindelofSpace E]
    {μ : Measure A} {f : A → E} (hf : Measurable f)
    (R : E → E → Prop)
    (hleft : ∀ y, IsClosed {x | R x y})
    (hright : ∀ x, IsClosed {y | R x y})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, R (f x) (f y)) :
    ∃ s : Set A, (∀ᵐ x ∂μ, x ∈ s) ∧ ∀ x ∈ s, ∀ y ∈ s, R (f x) (f y) := by
  let ν := μ.map f
  have hrows : ∀ᵐ x ∂μ, ∀ y ∈ ν.support, R (f x) y := by
    filter_upwards [h] with x hx
    exact Measure.support_subset_of_isClosed (hright (f x))
      ((ae_map_iff hf.aemeasurable (hright (f x)).measurableSet).mpr hx)
  have hall : ∀ x ∈ ν.support, ∀ y ∈ ν.support, R x y := by
    intro x hx y hy
    apply Measure.support_subset_of_isClosed (hleft y) _ hx
    apply (ae_map_iff hf.aemeasurable (hleft y).measurableSet).mpr
    exact hrows.mono (fun a ha => ha y hy)
  refine ⟨f ⁻¹' ν.support, ae_of_ae_map hf.aemeasurable Measure.support_mem_ae, ?_⟩
  exact fun x hx y hy => hall (f x) hx (f y) hy

theorem gram_rectangular
    {A H K : Type*} [MeasurableSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SecondCountableTopology H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [SecondCountableTopology K]
    {μ : Measure A} {a : A → H} {b : A → K}
    (ha : StronglyMeasurable a) (hb : StronglyMeasurable b)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      inner ℂ (a y) (a x) = inner ℂ (b y) (b x)) :
    ∃ s : Set A, (∀ᵐ x ∂μ, x ∈ s) ∧ ∀ x ∈ s, ∀ y ∈ s,
      inner ℂ (a y) (a x) = inner ℂ (b y) (b x) := by
  borelize H K
  exact continuous_relation_rectangular (ha.measurable.prodMk hb.measurable)
    (fun x y : H × K => inner ℂ y.1 x.1 = inner ℂ y.2 x.2)
    (fun y => isClosed_eq (by fun_prop) (by fun_prop))
    (fun x => isClosed_eq (by fun_prop) (by fun_prop)) h

end SFLean.Full.W.RESID205

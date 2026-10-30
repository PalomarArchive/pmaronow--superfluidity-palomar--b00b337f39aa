module

public import SFLean.W.THW008.L2Slice
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID13

theorem continuous_pair_diagonal
    {X E : Type*} [MeasurableSpace X] [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) (f : X → E) (hf : Measurable f)
    (C : E → E → ℂ) (hC : ∀ x, Continuous (C x))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, C (f x) (f y) = 0) :
    ∀ᵐ x ∂μ, C (f x) (f x) = 0 := by
  have hs : ∀ᵐ x ∂μ, f x ∈ (μ.map f).support :=
    (ae_map_iff hf.aemeasurable (Measure.isClosed_support.measurableSet)).mp
      Measure.support_mem_ae
  filter_upwards [h, hs] with x hx hsx
  have hz : {z | C (f x) z = 0} ∈ ae (μ.map f) :=
    (ae_map_iff hf.aemeasurable (isClosed_eq (hC _) continuous_const).measurableSet).mpr hx
  exact (Measure.support_subset_of_isClosed
    (isClosed_eq (hC _) continuous_const) hz) hsx

theorem gram_diagonal
    {X H K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SecondCountableTopology H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [SecondCountableTopology K]
    (μ : Measure X) (f : X → H) (g : X → K)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℂ (f y) (f x) = inner ℂ (g y) (g x)) :
    ∀ᵐ x ∂μ, ‖f x‖ ^ 2 = ‖g x‖ ^ 2 := by
  borelize H K
  have he := continuous_pair_diagonal μ (fun x => (f x, g x))
    (hf.prodMk hg).measurable
    (fun x y => inner ℂ y.1 x.1 - inner ℂ y.2 x.2)
    (fun x => by fun_prop) (h.mono fun x hx => hx.mono fun y hy => sub_eq_zero.mpr hy)
  filter_upwards [he] with x hx
  have hr := congrArg Complex.re (sub_eq_zero.mp hx)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).trans
    (hr.trans (norm_sq_eq_re_inner (𝕜 := ℂ) (g x)).symm)

end SFLean.Full.W.RESID13

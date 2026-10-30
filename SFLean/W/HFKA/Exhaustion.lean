module

public import SFLean.W.HFKA.Geometry
public import SFLean.W.HFKA.BridgeWeights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

namespace SFLean.Full.W.HFKA

open SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.BHYP

theorem pathWeight_inner_eventually (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (p : C(Defs.Paths.Time, Euclidean ι))
    (_hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw) :
    ∀ᶠ n in atTop, pathWeight (innerDomain G n) V t p = pathWeight G V t p := by
  by_cases hs : ∀ s, p s ∈ G
  · have hK : range p ⊆ G := by rintro _ ⟨s, rfl⟩; exact hs s
    filter_upwards [innerDomain_compact_eventually hG (isCompact_range p.continuous) hK]
      with n hn
    have hsn : ∀ s, p s ∈ innerDomain G n := fun s => hn (mem_range_self s)
    simp only [pathWeight, ite_eq_left hs, ite_eq_left hsn]
  · apply Eventually.of_forall
    intro n
    have hsn : ¬∀ s, p s ∈ innerDomain G n := by
      intro hn
      exact hs fun s => innerDomain_closure_subset G n (subset_closure (hn s))
    simp only [pathWeight, ite_eq_right hs, ite_eq_right hsn]

theorem euclideanKernel_inner_tendsto (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (_hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    Tendsto (fun n => euclideanKernel ι κ (innerDomain G n) V t x y) atTop
      (𝓝 (euclideanKernel ι κ G V t x y)) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  let p := euclideanBridgePath ι κ t x y
  have hp : Measurable p := measurable_euclideanBridgePath ι κ t x y
  have hi (ω : ι → Defs.Paths.Noise) : Integrable (fun s => V (p ω s)) Fix2.OP.timeLaw :=
    timePotential_integrable V hV M hbound (p ω) (p ω).continuous.measurable
  have ht : ∀ᵐ ω ∂bridgeNoiseLaw ι,
      Tendsto (fun n => pathWeight (innerDomain G n) V t (p ω)) atTop
        (𝓝 (pathWeight G V t (p ω))) := by
    apply Eventually.of_forall
    intro ω
    have he : (fun n => pathWeight (innerDomain G n) V t (p ω)) =ᶠ[atTop]
        (fun _ => pathWeight G V t (p ω)) :=
      pathWeight_inner_eventually ι G hG V t (p ω) (hi ω)
    exact tendsto_const_nhds.congr' he.symm
  have hI := tendsto_integral_of_dominated_convergence (μ := bridgeNoiseLaw ι)
    (F := fun n ω => pathWeight (innerDomain G n) V t (p ω))
    (f := fun ω => pathWeight G V t (p ω)) (fun _ => Real.exp (M*t.val))
    (fun n => Measurable.aestronglyMeasurable
      ((measurable_pathWeight (innerDomain G n) (innerDomain_open G n) V hV M hbound t).comp hp))
    (integrable_const (Real.exp (M*t.val)))
    (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pathWeight_nonneg (innerDomain G n) V t (p ω))]
      exact pathWeight_le_exp (innerDomain G n) V M hbound t (p ω) (hi ω)) ht
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hI.const_mul (gaussianDensity ι κ t x y))

end SFLean.Full.W.HFKA

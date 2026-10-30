module

public import SFLean.Full.Contrib.HFKA02.Nodes
public import SFLean.W.HFKA03.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK24S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.HFKA02 SFLean.Full.W.HFKA02

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem zeroKernel_norm_mono {G H : Set (Euclidean ι)}
    (hG : IsOpen G) (hH : IsOpen H) (hGH : G ⊆ H)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι (fun _ => 1) G (fun _ => 0) t x y‖ ≤
      ‖euclideanKernel ι (fun _ => 1) H (fun _ => 0) t x y‖ := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  let p := SFLean.Full.W.HFKA.euclideanBridgePath ι (fun _ => 1) t x y
  have hp : Measurable p := SFLean.Full.W.HFKA.measurable_euclideanBridgePath _ _ _ _ _
  have hi (U : Set (Euclidean ι)) (hU : IsOpen U) :=
    SFLean.Full.W.HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) U hU
      (fun _ => 0) measurable_const 0 (by simp) t p hp
  have hle : (∫ ω, pathWeight G (fun _ => 0) t (p ω) ∂bridgeNoiseLaw ι) ≤
      ∫ ω, pathWeight H (fun _ => 0) t (p ω) ∂bridgeNoiseLaw ι := by
    apply integral_mono (hi G hG) (hi H hH)
    intro ω
    change pathWeight G (fun _ => 0) t (p ω) ≤ pathWeight H (fun _ => 0) t (p ω)
    by_cases hs : ∀ s, p ω s ∈ G
    · have hsH : ∀ s, p ω s ∈ H := fun s => hGH (hs s)
      exact le_of_eq (by simp only [pathWeight, ite_eq_left hs, ite_eq_left hsH])
    · rw [show pathWeight G (fun _ => 0) t (p ω) = 0 from ite_eq_right hs]
      exact SFLean.Full.W.HFKA.pathWeight_nonneg _ _ _ _
  have hn (U : Set (Euclidean ι)) :
      0 ≤ gaussianDensity ι (fun _ => 1) t x y *
        ∫ ω, pathWeight U (fun _ => 0) t (p ω) ∂bridgeNoiseLaw ι :=
    mul_nonneg (SFLean.Full.W.HFKA03.zero_gaussian_nonneg t x y)
      (integral_nonneg fun _ => SFLean.Full.W.HFKA.pathWeight_nonneg _ _ _ _)
  change ‖((gaussianDensity ι (fun _ => 1) t x y *
    ∫ ω, pathWeight G (fun _ => 0) t (p ω) ∂bridgeNoiseLaw ι : ℝ) : ℂ)‖ ≤
      ‖((gaussianDensity ι (fun _ => 1) t x y *
    ∫ ω, pathWeight H (fun _ => 0) t (p ω) ∂bridgeNoiseLaw ι : ℝ) : ℂ)‖
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn G),
    abs_of_nonneg (hn H)] using
      mul_le_mul_of_nonneg_left hle (SFLean.Full.W.HFKA03.zero_gaussian_nonneg t x y)

theorem inner_kernelPair_tendsto {G : Set (Euclidean ι)} (hG : IsOpen G)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (t : Defs.Paths.Duration) (f g : Space ι G) :
    Tendsto (fun n => ∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) (innerDomain G n) (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) atTop
      (𝓝 (∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)))) := by
  let μ := (euclideanLaw ι).prod (euclideanLaw ι)
  let : SigmaFinite (euclideanLaw ι) := by
    change SigmaFinite ((EuclideanSpace.basisFun ι ℝ).toBasis.addHaar)
    infer_instance
  have hmeas (U : Set (Euclidean ι)) (hU : IsOpen U) :
      AEStronglyMeasurable (kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) U (fun _ => 0) t) f g) μ := by
    exact (((Lp.aestronglyMeasurable (g : EuclideanL2 ι)).comp_fst.star.mul
      (SFLean.Full.W.HFKA03.zeroKernel_measurable hU t).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (f : EuclideanL2 ι)).comp_snd)
  apply tendsto_integral_of_dominated_convergence
    (fun z => ‖kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z‖)
  · intro n
    exact hmeas _ (SFLean.Full.W.HFKA.innerDomain_open G n)
  · exact (hP.1 t.val t.property f g).1.norm
  · intro n
    apply Eventually.of_forall
    intro z
    simp only [kernelPair, norm_mul, norm_star]
    gcongr
    exact zeroKernel_norm_mono (SFLean.Full.W.HFKA.innerDomain_open G n) hG
      (subset_closure.trans (SFLean.Full.W.HFKA.innerDomain_closure_subset G n)) t z.1 z.2
  · apply Eventually.of_forall
    intro z
    exact (tendsto_const_nhds.mul
      (SFLean.Full.W.HFKA.euclideanKernel_inner_tendsto ι (fun _ => 1) (by simp)
        G hG (fun _ => 0) measurable_const 0 (by simp) t z.1 z.2)).mul
      tendsto_const_nhds

end SFLean.Full.W.UFK24S

module

public import SFLean.W.UFK23S.GaussianLaw
public import SFLean.W.UFK23.EndpointReduction
public import SFLean.W.HFKA03.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK23S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.UFK23

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bridgeAverage (G : Set (Euclidean ι)) (t : SFLean.Full.Defs.Paths.Duration)
    (z : Euclidean ι × Euclidean ι) : ℝ :=
  ∫ noise, pathWeight G (fun _ => 0) t
    (bridgePoint ι (fun _ => 1) t z.1 z.2 noise) ∂bridgeNoiseLaw ι

theorem bridgeAverage_measurable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : SFLean.Full.Defs.Paths.Duration) : Measurable (bridgeAverage G t) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  have hw := (SFLean.Full.W.HFKA.measurable_pathWeight G hG (fun _ => 0)
    measurable_const 0 (by simp) t).comp
      (SFLean.Full.W.HFKA03.measurable_jointBridge (fun _ => 1) t)
  exact (hw.stronglyMeasurable.integral_prod_right' (ν := bridgeNoiseLaw ι)).measurable

theorem bridgeAverage_mem_Icc (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : SFLean.Full.Defs.Paths.Duration) (z : Euclidean ι × Euclidean ι) :
    bridgeAverage G t z ∈ Icc (0 : ℝ) 1 := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  refine ⟨integral_nonneg (fun _ => SFLean.Full.W.HFKA.pathWeight_nonneg _ _ _ _), ?_⟩
  have hb := SFLean.Full.W.HFKA.bridgeWeight_integral_le (bridgeNoiseLaw ι)
    G hG (fun _ => 0) measurable_const 0 (by simp) t
    (SFLean.Full.W.HFKA.euclideanBridgePath ι (fun _ => 1) t z.1 z.2)
    (SFLean.Full.W.HFKA.measurable_euclideanBridgePath ι (fun _ => 1) t z.1 z.2)
  simpa only [zero_mul, Real.exp_zero, bridgeAverage,
    SFLean.Full.W.HFKA.euclideanBridgePath, ContinuousMap.coe_mk] using hb

theorem brownianPair_preserving (t : SFLean.Full.Defs.Paths.Duration) :
    MeasurePreserving
      (fun p : BrownianSample ι => (p.1, brownianEndpoint ι t.val p))
      (brownianSampleLaw ι) (gaussianPairLaw (ι := ι) t) := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let : SFinite (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  have hm : MeasurePreserving
      (fun p : BrownianSample ι => (p.1, endpointNoise ι p.2))
      (brownianSampleLaw ι)
      ((euclideanLaw ι).prod (stdGaussian (Euclidean ι))) :=
    (MeasurePreserving.id (euclideanLaw ι)).prod
      (SFLean.Full.W.UFK23.endpointNoise_preserving (ι := ι))
  exact (gaussian_pair_preserving (ι := ι) t).comp hm

theorem kernel_pairing_eq_weighted (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : SFLean.Full.Defs.Paths.Duration) (f g : EuclideanL2 ι) :
    (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
    ∫ p : BrownianSample ι,
      (bridgeAverage G t (p.1, brownianEndpoint ι t.val p) : ℂ) *
        (star (g p.1) * f (brownianEndpoint ι t.val p)) ∂brownianSampleLaw ι := by
  let F (z : Euclidean ι × Euclidean ι) : ℂ :=
    (bridgeAverage G t z : ℂ) * (star (g z.1) * f z.2)
  have hF : Measurable F :=
    ((Complex.measurable_ofReal.comp (bridgeAverage_measurable G hG t)).mul
      ((Complex.continuous_conj.measurable.comp
        ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)))
  have hd : Measurable (fun z : Euclidean ι × Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t z.1 z.2)) := by
    unfold gaussianDensity
    fun_prop
  have hnon (z : Euclidean ι × Euclidean ι) :
      0 ≤ gaussianDensity ι (fun _ => 1) t z.1 z.2 :=
    SFLean.Full.W.HFKA03.zero_gaussian_nonneg t z.1 z.2
  calc
    _ = ∫ z, F z ∂gaussianPairLaw (ι := ι) t := by
      unfold gaussianPairLaw
      rw [integral_withDensity_eq_integral_toReal_smul hd
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp only [ENNReal.toReal_ofReal (hnon z)]
      simp only [F, kernelPair, euclideanKernel, bridgeAverage,
        Complex.ofReal_mul, Complex.real_smul]
      ring
    _ = ∫ p : BrownianSample ι, F (p.1, brownianEndpoint ι t.val p)
        ∂brownianSampleLaw ι := by
      have hm := brownianPair_preserving (ι := ι) t
      rw [← hm.map_eq]
      exact integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable
    _ = _ := rfl

end SFLean.Full.W.UFK23S

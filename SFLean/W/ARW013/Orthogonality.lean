module

public import SFLean.W.ARW013.MidpointSymmetry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW013
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem BridgeIncrementOrthogonalityStatement_holds :
    SFLean.Full.Area.BridgeIncrementOrthogonalityStatement := by
  intro hmid hid hch hmom t X d l m hlm i j
  let μ := singleBridge t X (X+d)
  let ν := midpointNoiseLaw t m
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  let := hμ
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    unfold midpointNoiseLaw
    infer_instance
  let := hν
  have hli : MemLp (fun x => areaIncrement l X x i) 2 μ :=
    ((hmom hmid hid hch t X d l).1).eval_piLp i
  have hmi : MemLp (fun x => areaIncrement m X x j) 2 μ :=
    ((hmom hmid hid hch t X d m).1).eval_piLp j
  have hI : Integrable (fun x => areaIncrement l X x i * areaIncrement m X x j) μ :=
    hli.integrable_mul hmi
  refine ⟨hI, ?_⟩
  let J : Path → (Fin (2^m+1) → R3) × (Fin (2^m) → R3) :=
    fun x => (dyadicVertices m x, midpointResidual m x)
  have hJ : Continuous J :=
    (continuous_dyadicVertices m).prodMk (continuous_midpointResidual m)
  let F : ((Fin (2^m+1) → R3) × (Fin (2^m) → R3)) → ℝ :=
    fun p => coarseIncrement l m hlm X p.1 i * detailIncrement m p.1 p.2 j
  have hco : Continuous (fun p : (Fin (2^m+1) → R3) × (Fin (2^m) → R3) =>
      coarseIncrement l m hlm X p.1) :=
    (continuous_coarseIncrement l m hlm X).comp continuous_fst
  have hF : Continuous F :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hco).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp (continuous_detailIncrement m))
  have hFJ (x : Path) :
      F (J x) = areaIncrement l X x i * areaIncrement m X x j := by
    dsimp only [F, J]
    rw [coarseIncrement_dyadic, detailIncrement_dyadic hid]
  have hpush : μ.map J = (μ.map (dyadicVertices m)).prod ν := hmid t X (X+d) m
  have hIF : Integrable F ((μ.map (dyadicVertices m)).prod ν) := by
    rw [← hpush]
    apply (integrable_map_measure hF.aestronglyMeasurable hJ.measurable.aemeasurable).2
    simpa only [Function.comp_def, hFJ] using hI
  change (∫ x, areaIncrement l X x i * areaIncrement m X x j ∂μ) = 0
  calc
    _ = ∫ x, F (J x) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => (hFJ x).symm)
    _ = ∫ p, F p ∂μ.map J :=
      (integral_map hJ.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂(μ.map (dyadicVertices m)).prod ν := by rw [hpush]
    _ = ∫ v, ∫ r, F (v, r) ∂ν ∂μ.map (dyadicVertices m) := integral_prod F hIF
    _ = ∫ _, (0 : ℝ) ∂μ.map (dyadicVertices m) := by
      apply integral_congr_ae
      filter_upwards [hIF.prod_right_ae] with v hv
      exact midpoint_detail_mean t m v (coarseIncrement l m hlm X v i) j hv
    _ = 0 := integral_zero _ _

end SFLean.Full.W.ARW013

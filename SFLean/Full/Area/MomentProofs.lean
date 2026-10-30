module

public import SFLean.Full.Area.Targets
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Exact coordinate projection and elementary deterministic interfaces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

theorem norm_sq_three (d : R3) : ‖d‖^2 = (d 0)^2+(d 1)^2+(d 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem heat_density_bound : HeatDensityBoundStatement := by
  intro t d
  have ht := t.property
  have hbase : 0 < 4*Real.pi*t.val := by positivity
  have hpow : 0 < Real.rpow (4*Real.pi*t.val) (-3/2 : ℝ) := Real.rpow_pos_of_pos hbase _
  refine ⟨mul_pos hpow (Real.exp_pos _), ?_⟩
  unfold heatDensity
  have hexp : Real.exp (-‖d‖^2/(4*t.val)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hexp hpow.le).trans_eq (mul_one _)

theorem bridge_coordinate_projection : BridgeCoordinateProjectionStatement := by
  intro h t X d
  obtain ⟨hmem, hmean, hcov⟩ := h t X d
  have hprob : IsProbabilityMeasure (singleBridge t X (X+d)) := by
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  let := hprob
  have hi := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcoord : (∫ x, singleArea X x 2 ∂singleBridge t X (X+d)) = 0 := by
    rw [← eval_integral_piLp (fun i => hi.eval_piLp i) 2, hmean]
    rfl
  refine ⟨hmem.eval_piLp 2, ?_, hcoord, ?_⟩
  · simpa only [pow_two] using (hcov 2 2).1
  · have hc := (hcov 2 2).2
    simpa only [pow_two] using (show (∫ x, singleArea X x 2 * singleArea X x 2
      ∂singleBridge t X (X+d)) = t.val^2/3+t.val*perpendicularSquared d/6 from by
        rw [hc]
        norm_num [bridgeCovariance, delta, norm_sq_three, perpendicularSquared]
        ring)

theorem bridge_covariance_matrix (h : BridgeExactMomentsStatement) :
    BridgeCovarianceMatrixStatement := by
  intro t X d
  obtain ⟨hmem, hmean, hcov⟩ := h t X d
  have hprob : IsProbabilityMeasure (singleBridge t X (X+d)) := by
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  let := hprob
  have hi := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hm (i : Fin 3) : (∫ x, singleArea X x i ∂singleBridge t X (X+d)) = 0 := by
    rw [← eval_integral_piLp (fun j => hi.eval_piLp j) i, hmean]
    rfl
  ext i j
  change ProbabilityTheory.covariance (fun x => singleArea X x i)
    (fun x => singleArea X x j) (singleBridge t X (X+d)) = _
  rw [ProbabilityTheory.covariance_eq_sub (hmem.eval_piLp i) (hmem.eval_piLp j)]
  simpa only [Pi.mul_apply, hm, zero_mul, sub_zero] using (hcov i j).2

theorem wiener_covariance_matrix (hconv : WienerConvergenceStatement)
    (hmom : WienerExactMomentsStatement) : WienerCovarianceMatrixStatement := by
  have hprob : IsProbabilityMeasure wiener3 := by
    unfold wiener3 noise3Law noiseLaw
    infer_instance
  let := hprob
  have hmem := hconv.2.1
  have hi := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hm (i : Fin 3) : (∫ x, singleArea 0 x i ∂wiener3) = 0 := by
    rw [← eval_integral_piLp (fun j => hi.eval_piLp j) i, hmom.1]
    rfl
  ext i j
  change ProbabilityTheory.covariance (fun x => singleArea 0 x i)
    (fun x => singleArea 0 x j) wiener3 = _
  rw [ProbabilityTheory.covariance_eq_sub (hmem.eval_piLp i) (hmem.eval_piLp j)]
  simpa only [Pi.mul_apply, hm, zero_mul, sub_zero] using (hmom.2.1 i j).2

theorem polygon_shoelace : PolygonShoelaceStatement := by
  intro n v
  simp only [polygonSum, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [cross3, crossProduct]
  ring

theorem probability_cauchy : ProbabilityCauchyStatement := by
  intro μ hprob f hf
  let := hprob
  have hs := hf.integrable_sq
  have ha : Integrable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  let b : ℝ := ∫ x, |f x| ∂μ
  have hmul := ha.const_mul (2*b)
  have hsub : Integrable (fun x => (f x)^2-(2*b)*|f x|) μ := hs.sub hmul
  have hid : (∫ x, (|f x|-b)^2 ∂μ) = (∫ x, (f x)^2 ∂μ)-b^2 := by
    calc
      _ = ∫ x, (f x)^2-(2*b)*|f x|+b^2 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by dsimp only; rw [sub_sq, sq_abs]; ring)
      _ = _ := by
        rw [integral_add hsub (integrable_const _), integral_sub hs hmul,
          integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
        change (∫ x, (f x)^2 ∂μ)-(2*b)*b+b^2 = (∫ x, (f x)^2 ∂μ)-b^2
        ring
  have hnonneg : 0 ≤ ∫ x, (|f x|-b)^2 ∂μ := integral_nonneg (fun x => sq_nonneg (|f x|-b))
  rw [hid] at hnonneg
  have hsnonneg : 0 ≤ ∫ x, (f x)^2 ∂μ := integral_nonneg (fun x => sq_nonneg (f x))
  have hsqrt := Real.sq_sqrt hsnonneg
  have hsqrt0 := Real.sqrt_nonneg (∫ x, (f x)^2 ∂μ)
  refine ⟨hs, ha, ?_⟩
  change b ≤ _
  nlinarith

theorem conditional_l1_transfer : ConditionalL1TransferStatement := by
  intro h t X d R hR hd m σ hm hmass hle
  obtain ⟨hi, hb⟩ := h t X d R hR hd
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have his := hi.mono_measure hle
  refine ⟨his.smul_measure (ENNReal.inv_ne_top.mpr hm0), ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal, smul_eq_mul]
  have hmono := integral_mono_measure hle (ae_of_all _ (fun x => abs_nonneg (singleArea X x 2))) hi
  convert mul_le_mul_of_nonneg_left (hmono.trans hb) (inv_nonneg.mpr m.property) using 1 <;>
    first | rfl | exact mul_comm _ _

theorem bridge_l1_transfer : BridgeL1TransferStatement := by
  intro _ hheat hcs hpaper t X d R hR hd
  obtain ⟨hm, _, _, heq⟩ := hpaper t X d
  have hprob : IsProbabilityMeasure (singleBridge t X (X+d)) := by
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  obtain ⟨_, hi, hb⟩ := hcs (singleBridge t X (X+d)) hprob (fun x => singleArea X x 2) hm
  rw [heq] at hb
  have ht := t.property
  have hperp : perpendicularSquared d ≤ R^2 := by
    have hn := norm_nonneg d
    have hn' := norm_sq_three d
    unfold perpendicularSquared
    nlinarith [sq_nonneg (d 2)]
  have hsqrt : Real.sqrt (t.val^2/3+t.val*perpendicularSquared d/6) ≤
      Real.sqrt (t.val^2/3+t.val*R^2/6) := Real.sqrt_le_sqrt (by nlinarith)
  have hp := hheat t d
  have hscale : unnormalizedBridge t X (X+d) =
      ENNReal.ofReal (heatDensity t d) • singleBridge t X (X+d) := by
    unfold unnormalizedBridge
    congr 2
    abel_nf
  rw [hscale]
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hp.1.le, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hb.trans hsqrt) hp.1.le).trans
    (mul_le_mul_of_nonneg_right hp.2 (Real.sqrt_nonneg _))

theorem lattice_scaling_transfer : LatticeScalingTransferStatement := by
  intro h n v a c
  simpa only [smul_zero, zero_add] using h n (fun k => integerVector (v k)) 0 a c

theorem assemble_downstream (hborel : AreaBorelStatement) (hend : AreaEndpointBoundStatement)
    (hsquare : MixtureSquareBoundStatement) (hdom : DominatedMixtureTransferStatement)
    (hpaper : PaperBridgeL1Statement) (hcond : ConditionalL1TransferStatement)
    (href : BridgeReferenceMomentStatement) (hsegment : BridgeSegmentDisintegrationStatement)
    (hsplit : EuclideanBridgeSplitStatement) (hfourth : BridgeEndpointFourthStatement)
    (hslab : BridgeSlabMomentTransferStatement) (hsim : PolygonSimilarityStatement) :
    DownstreamAreaStatement := by
  exact ⟨hdom hborel hend hsquare, hcond hpaper, hslab hborel href hsegment hsplit hfourth,
    polygon_shoelace, lattice_scaling_transfer hsim⟩

end SFLean.Full.Area

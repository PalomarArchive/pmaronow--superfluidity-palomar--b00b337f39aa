module

public import SFLean.W.UFK22O.Taylor
public import SFLean.W.UFK18S.KernelFacts

@[expose] public section

/-! The pointwise quadratic remainder bound for the literal periodic kernels, and its
integrated form against carrier vectors through the zero-field contraction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem lift_remainder_abs_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (hsmall : M * t.val ≤ 1) (X Y : Euclidean ι) :
    |gaussianDensity ι κ t X Y * ∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t X Y noise) ∂bridgeNoiseLaw ι -
      gaussianDensity ι κ t X Y * ∫ noise, pathWeight G V t
        (HFKA.periodicBridgePath ι L κ t X Y noise) ∂bridgeNoiseLaw ι -
      gaussianDensity ι κ t X Y * ∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t X Y noise) *
          (t.val * ∫ u, V (HFKA.periodicBridgePath ι L κ t X Y noise u) ∂Fix2.OP.timeLaw)
            ∂bridgeNoiseLaw ι| ≤
      (M * t.val)^2 * (gaussianDensity ι κ t X Y * ∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t X Y noise) ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  set p := HFKA.periodicBridgePath ι L κ t X Y with hp_def
  have hp : Measurable p := HFKA.measurable_periodicBridgePath ι L κ t X Y
  have hg := HFKA.gaussianDensity_nonneg ι κ hκ t X Y
  have hw0 : Integrable (fun noise => pathWeight G (fun _ => 0) t (p noise)) (bridgeNoiseLaw ι) :=
    HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG (fun _ => 0) measurable_const 0
      (by intro _; simp) t p hp
  have hw : Integrable (fun noise => pathWeight G V t (p noise)) (bridgeNoiseLaw ι) :=
    HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG V hV M hb t p hp
  have hj : Integrable (fun noise => pathWeight G (fun _ => 0) t (p noise) *
      (t.val * ∫ u, V (p noise u) ∂Fix2.OP.timeLaw)) (bridgeNoiseLaw ι) :=
    (HFKA05.bridgeMoment_integrable (bridgeNoiseLaw ι) G hG V hV M hM hb t p hp 1).neg.congr
      (ae_of_all _ fun noise => by
        simp only [Pi.neg_apply]
        rw [pathMomentTerm_one, neg_neg])
  have hdiff : Integrable (fun noise => pathWeight G (fun _ => 0) t (p noise) -
      pathWeight G V t (p noise)) (bridgeNoiseLaw ι) := hw0.sub hw
  have hint : ∀ noise, |pathWeight G (fun _ => 0) t (p noise) - pathWeight G V t (p noise) -
      pathWeight G (fun _ => 0) t (p noise) * (t.val * ∫ u, V (p noise u) ∂Fix2.OP.timeLaw)| ≤
        (M * t.val)^2 * pathWeight G (fun _ => 0) t (p noise) := by
    intro noise
    have h := UFK16S.pathTaylor_error_survival G V M hM hb t (p noise)
      (HFKA.timePotential_integrable V hV M hb (p noise) (p noise).continuous.measurable) hsmall
    rw [pathMomentTerm_one] at h
    rw [← abs_neg]
    convert h using 2
    ring
  have hsplit : (∫ noise, (pathWeight G (fun _ => 0) t (p noise) - pathWeight G V t (p noise) -
      pathWeight G (fun _ => 0) t (p noise) * (t.val * ∫ u, V (p noise u) ∂Fix2.OP.timeLaw))
        ∂bridgeNoiseLaw ι) =
      (∫ noise, pathWeight G (fun _ => 0) t (p noise) ∂bridgeNoiseLaw ι) -
        (∫ noise, pathWeight G V t (p noise) ∂bridgeNoiseLaw ι) -
        ∫ noise, pathWeight G (fun _ => 0) t (p noise) *
          (t.val * ∫ u, V (p noise u) ∂Fix2.OP.timeLaw) ∂bridgeNoiseLaw ι := by
    rw [integral_sub hdiff hj, integral_sub hw0 hw]
  have hbound : |∫ noise, (pathWeight G (fun _ => 0) t (p noise) - pathWeight G V t (p noise) -
      pathWeight G (fun _ => 0) t (p noise) * (t.val * ∫ u, V (p noise u) ∂Fix2.OP.timeLaw))
        ∂bridgeNoiseLaw ι| ≤
      (M * t.val)^2 * ∫ noise, pathWeight G (fun _ => 0) t (p noise) ∂bridgeNoiseLaw ι := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (hw0.const_mul _) (ae_of_all _ hint))
  rw [← mul_sub, ← mul_sub, ← hsplit, abs_mul, abs_of_nonneg hg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hbound hg

theorem remainder_norm_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (hsmall : M * t.val ≤ 1) (x y : Periodic ι L) :
    ‖periodicKernel ι L κ G (fun _ => 0) t x y - periodicKernel ι L κ G V t x y -
        (momentKernel ι L κ G V t x y : ℂ)‖ ≤
      (M * t.val)^2 * (periodicMass ι L κ G (fun _ => 0) t x y).toReal := by
  have ha := periodicMass_toReal_series κ hκ G hG (fun _ => 0) measurable_const 0 le_rfl
    (by intro _; simp) t x y
  have hbs := periodicMass_toReal_series κ hκ G hG V hV M hM hb t x y
  have hc := momentKernel_series κ hκ G hG V hV M hM hb t x y
  rw [HFKA06.periodicKernel_zero_eq ι L κ hκ G hG,
    UFK18S.periodicKernel_eq ι L κ hκ G hG V hV M hM hb t x y, ha.2, hbs.2, hc.2,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    ← ha.1.tsum_sub hbs.1, ← (ha.1.sub hbs.1).tsum_sub hc.1, ← tsum_mul_left]
  have hd := fun k : ι → ℤ => lift_remainder_abs_le κ hκ G hG V hV M hM hb t hsmall
    (basePoint ι L x) (liftPoint ι L y k)
  have hsum : Summable (fun k : ι → ℤ => ‖(gaussianDensity ι κ t (basePoint ι L x)
      (liftPoint ι L y k) * ∫ noise, pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise)
          ∂bridgeNoiseLaw ι -
      gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) * ∫ noise, pathWeight G V t
        (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise)
          ∂bridgeNoiseLaw ι -
      gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) * ∫ noise,
        pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise) *
          (t.val * ∫ u, V (HFKA.periodicBridgePath ι L κ t (basePoint ι L x)
            (liftPoint ι L y k) noise u) ∂Fix2.OP.timeLaw) ∂bridgeNoiseLaw ι)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact hd k) (ha.1.mul_left _)
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  exact hsum.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hd k) (ha.1.mul_left _)

end SFLean.Full.W.UFK22O

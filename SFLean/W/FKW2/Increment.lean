module

public import SFLean.W.FKW2.EndpointLaw

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW2

open SFLean.Full.W.CC01.CFK SFLean.Full.Contrib.FKP

theorem freeIncrementEnergy_eq_norm (N : ℕ) (t : ℝ) (g : ContainerL2 N) :
    freeIncrementEnergy N t g =
      ENNReal.ofReal (‖pullStart N g - pullEnd N t g‖ ^ 2) := by
  let : SFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hg : Measurable g := (Lp.stronglyMeasurable g).measurable
  have hm : Measurable (fun p : Ambient N × Ambient N =>
      ENNReal.ofReal (‖g (p.1 + Real.sqrt (2 * t) • p.2) - g p.1‖ ^ 2)) := by
    have hc : Continuous (fun p : Ambient N × Ambient N =>
        p.1 + Real.sqrt (2 * t) • p.2) := by fun_prop
    exact ((hg.comp hc.measurable).sub (hg.comp measurable_fst)).norm.pow_const 2
      |>.ennreal_ofReal
  have hp := (MeasurePreserving.id (ambientLaw N)).prod (endpointNoise_preserving N)
  calc
    _ = ∫⁻ p : Ambient N × Ambient N,
        ENNReal.ofReal (‖g (p.1 + Real.sqrt (2 * t) • p.2) - g p.1‖ ^ 2)
          ∂(ambientLaw N).prod (ProbabilityTheory.stdGaussian (Ambient N)) :=
      (lintegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ p, ENNReal.ofReal (‖g (endpoint N t p) - g p.1‖ ^ 2) ∂sampleLaw N :=
      (hp.lintegral_comp hm).symm
    _ = ∫⁻ p, ENNReal.ofReal (‖(pullStart N g - pullEnd N t g) p‖ ^ 2)
        ∂sampleLaw N := by
      apply lintegral_congr_ae
      filter_upwards [pullStart_ae N g, pullEnd_ae N t g,
        Lp.coeFn_sub (pullStart N g) (pullEnd N t g)] with p h0 h1 hs
      rw [hs, Pi.sub_apply, h0, h1, norm_sub_rev]
    _ = _ := by
      rw [OAI.IndicatorStrong.norm_sq_integral,
        ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp _).integrable_norm_pow (by norm_num))
          (Eventually.of_forall fun p => sq_nonneg _)]

theorem increment_norm_le (N : ℕ) (U : Set R3) (a t : ℝ) (hU : IsOpen U)
    (g : ContainerL2 N) :
    ‖pullStart N g - pullEnd N t g‖ ^ 2 ≤
      4 * (‖g‖ ^ 2 - (inner ℂ (pullStart N g)
        (survivalMultiplier N U a t hU (pullEnd N t g))).re) := by
  have h := SFLean.Full.W.FKP.endpoint_deficit_le_twice_killed
    (pullStart N) (pullEnd N t) (survivalMultiplier N U a t hU)
    (survival_reflection N U a t hU) g
  rw [ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right] at h
  have he := norm_sub_sq (𝕜 := ℂ) (pullStart N g) (pullEnd N t g)
  simp only [LinearIsometry.norm_map] at he
  change ‖pullStart N g - pullEnd N t g‖ ^ 2 =
    ‖g‖ ^ 2 - 2 * (inner ℂ (pullStart N g) (pullEnd N t g)).re + ‖g‖ ^ 2 at he
  change ‖g‖ ^ 2 - (inner ℂ (pullStart N g) (pullEnd N t g)).re ≤
    2 * (‖g‖ ^ 2 - (inner ℂ (pullStart N g)
      (survivalMultiplier N U a t hU (pullEnd N t g))).re) at h
  nlinarith

theorem freeIncrementEnergy_le_path_deficit (N : ℕ) (U : Set R3) (a t : ℝ)
    (hU : IsOpen U) (g : ContainerL2 N) :
    freeIncrementEnergy N t g ≤ ENNReal.ofReal
      (4 * (‖g‖ ^ 2 - (inner ℂ (pullStart N g)
        (survivalMultiplier N U a t hU (pullEnd N t g))).re)) := by
  rw [freeIncrementEnergy_eq_norm]
  exact ENNReal.ofReal_le_ofReal (increment_norm_le N U a t hU g)

end SFLean.Full.W.FKW2

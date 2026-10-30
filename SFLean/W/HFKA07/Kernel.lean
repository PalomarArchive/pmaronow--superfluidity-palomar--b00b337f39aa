module

public import SFLean.Full.Contrib.HFKA.Nodes
public import SFLean.W.CC01.CFK.MotionKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA07
open Operators Contrib.BHYP Defs

variable {N : ℕ}

theorem gaussianDensity_endpoint (t : Paths.Duration) (X Y : Ambient N) :
    gaussianDensity (Direction N) (fun _ => 1) t X Y =
      (Paths.endpointWeight N t (Fix2.OP.configurationStart X)
        (Fix2.OP.configurationStart Y)).toReal := by
  have ht := t.property
  have hC : 0 < 4 * Real.pi * t.val := by positivity
  have hr : (Real.rpow (4 * Real.pi * t.val) (-1 / 2 : ℝ)) ^ 3 =
      Real.rpow (4 * Real.pi * t.val) (-3 / 2 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
    norm_num
  unfold gaussianDensity Paths.endpointWeight
  rw [ENNReal.toReal_prod, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp only [mul_one, ENNReal.toReal_ofReal (PATH005.heatDensity_pos t _).le]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr]
  unfold Paths.heatDensity
  congr 1
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    Fix2.OP.configurationStart, position, WithLp.ofLp_toLp]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

theorem bridgePoint_configuration (t : Paths.Duration) (X Y : Ambient N)
    (ω : Direction N → Paths.Noise) (s : Paths.Time) :
    Fix2.OP.configurationStart (bridgePoint (Direction N) (fun _ => 1) t X Y ω s) =
      Paths.euclideanPaths N t (Fix2.OP.configurationStart X)
        (Fix2.OP.configurationStart Y) ω s := by
  ext i c
  simp [Fix2.OP.configurationStart, position, bridgePoint, Paths.euclideanPaths]

theorem euclideanKernel_labelledMass (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (t : Paths.Duration) (X Y : Ambient N) :
    euclideanKernel (Direction N) (fun _ => 1) (containerAllowed N U a) (fun _ => 0) t X Y =
      ((CC01.CFK.labelledMass N U a t X Y).toReal : ℂ) := by
  let S := Paths.containerSurvives N Fix2.OP.unitLength a U
  let F := Paths.euclideanPaths N t (Fix2.OP.configurationStart X) (Fix2.OP.configurationStart Y)
  have hS : MeasurableSet S :=
    (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.measurableSet
  have hF : Measurable F := Paths.measurable_euclideanPaths N t _ _
  have hw (ω : Direction N → Paths.Noise) :
      pathWeight (containerAllowed N U a) (fun _ => 0) t
        (bridgePoint (Direction N) (fun _ => 1) t X Y ω) =
        (F ⁻¹' S).indicator (1 : (Direction N → Paths.Noise) → ℝ) ω := by
    have he : (∀ s, bridgePoint (Direction N) (fun _ => 1) t X Y ω s ∈
        containerAllowed N U a) ↔ F ω ∈ S := by
      apply forall_congr'
      intro s
      rw [← F2OP008.configurationStart_allowed, bridgePoint_configuration]
    simp only [pathWeight, integral_zero, mul_zero, neg_zero, Real.exp_zero]
    by_cases h : F ω ∈ S
    · rw [if_pos (he.mpr h), indicator_of_mem (show ω ∈ F ⁻¹' S from h)]
      rfl
    · rw [if_neg (not_iff_not.mpr he |>.mpr h), indicator_of_notMem (show ω ∉ F ⁻¹' S from h)]
  unfold euclideanKernel CC01.CFK.labelledMass Paths.euclideanBridge
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  congr 1
  rw [gaussianDensity_endpoint]
  congr 1
  simp_rw [hw]
  rw [integral_indicator_one (hF hS)]
  rw [Paths.normalizedEuclideanBridge, Measure.map_apply hF hS]
  rfl

theorem kernelPair_integral_congr {X : Type} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℂ) (f₁ f₂ g₁ g₂ : Lp ℂ 2 μ)
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (∫ z, kernelPair μ K f₁ g₁ z ∂(μ.prod μ)) =
      ∫ z, kernelPair μ K f₂ g₂ z ∂(μ.prod μ) :=
  congrArg₂ (fun f g : Lp ℂ 2 μ => ∫ z, kernelPair μ K f g z ∂(μ.prod μ)) hf hg

end SFLean.Full.W.HFKA07

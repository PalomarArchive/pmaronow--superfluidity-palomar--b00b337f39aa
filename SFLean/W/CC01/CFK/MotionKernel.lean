module

public import SFLean.W.CC01.CFK.MotionAverage
public import SFLean.W.CC01.CDT.KernelLaws
public import SFLean.W.FOX013.Disintegration

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CFK

attribute [local irreducible] Paths.euclideanBridge Paths.normalizedEuclideanBridge

def labelledMass (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) : ℝ≥0∞ :=
  Paths.euclideanBridge N β (Fix2.OP.configurationStart X) (Fix2.OP.configurationStart Y)
    (Paths.containerSurvives N Fix2.OP.unitLength a U)

theorem labelledMass_finite (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) : labelledMass N U a β X Y ≠ ⊤ :=
  ne_top_of_le_ne_top (PATH005.endpoint_weight_ne_top N β 0 0)
    (PATH005.euclidean_bridge_le N β _ _ _)

theorem labelledMass_measurable (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) : Measurable (fun z : Ambient N × Ambient N =>
      labelledMass N U a β z.1 z.2) := by
  exact ((Measure.measurable_coe
    (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.measurableSet).comp
      (SLW015.measurable_euclidean_bridge N β)).comp
        ((F2OP008.continuous_configurationStart N).measurable.prodMap
          (F2OP008.continuous_configurationStart N).measurable)

theorem observable_bridge_integral (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (g : Ambient N → ℂ) (X Y : Paths.Start N) :
    (∫ x, observable N U a g x ∂Paths.euclideanBridge N β X Y) =
      ((Paths.euclideanBridge N β X Y
        (Paths.containerSurvives N Fix2.OP.unitLength a U)).toReal : ℂ) *
          g (F2OP008.assembleConfiguration Y) := by
  let S := Paths.containerSurvives N Fix2.OP.unitLength a U
  have hS : MeasurableSet S :=
    (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.measurableSet
  change (∫ x, S.indicator (fun x => g (F2OP008.assembleConfiguration (x 1))) x
    ∂Paths.euclideanBridge N β X Y) = _
  rw [integral_indicator hS]
  have he : ∀ᵐ x ∂(Paths.euclideanBridge N β X Y).restrict S, x (1 : Paths.Time) = Y := by
    have hh := Measure.ae_smul_measure (Paths.OAIBridge.euclidean_endpoint N β X Y).2
      (Paths.endpointWeight N β X Y)
    simpa only [Paths.euclideanBridge,
      show Paths.oneTime = (1 : Paths.Time) from Subtype.ext rfl] using
        ((ae_restrict_of_ae (s := S) hh).mono fun x hx => hx.2)
  calc
    _ = ∫ _ in S, g (F2OP008.assembleConfiguration Y) ∂Paths.euclideanBridge N β X Y :=
      integral_congr_ae (he.mono fun x hx => by rw [hx])
    _ = _ := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Complex.real_smul]

theorem labelled_integral_eq_motionAverage (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (g : Ambient N → ℂ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hgC : ∀ X, ‖g X‖ ≤ C) (X : Ambient N) :
    (∫ Y, (labelledMass N U a β X Y).toReal * g Y ∂ambientLaw N) =
      motionAverage N U a β.val g X := by
  let K := fun Y => Paths.euclideanBridge N β (Fix2.OP.configurationStart X) Y
  have hK : Measurable K := (SLW015.measurable_euclidean_bridge N β).of_uncurry_left
  have hm : Measurable (SLW015.euclideanMotion N β (Fix2.OP.configurationStart X)) :=
    (SLW015.continuous_euclideanMotion N β).measurable.of_uncurry_left
  let : IsProbabilityMeasure ((Paths.configurationLebesgue N).bind K) := by
    change IsProbabilityMeasure ((Paths.configurationLebesgue N).bind
      (fun Y => Paths.euclideanBridge N β (Fix2.OP.configurationStart X) Y))
    rw [SLW015.motion_from_bridges]
    infer_instance
  have hi : Integrable (observable N U a g) ((Paths.configurationLebesgue N).bind K) :=
    Integrable.of_bound (observable_measurable N U a hU g hg).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => observable_bound N U a g C hC hgC x)
  calc
    _ = ∫ Y, ((Paths.euclideanBridge N β (Fix2.OP.configurationStart X) Y
        (Paths.containerSurvives N Fix2.OP.unitLength a U)).toReal : ℂ) *
          g (F2OP008.assembleConfiguration Y) ∂Paths.configurationLebesgue N := by
      convert (F2OP008.configurationStart_measurePreserving N).integral_comp
        (F2OP008.configurationHomeomorph N).measurableEmbedding
        (fun Y => ((Paths.euclideanBridge N β (Fix2.OP.configurationStart X) Y
          (Paths.containerSurvives N Fix2.OP.unitLength a U)).toReal : ℂ) *
            g (F2OP008.assembleConfiguration Y)) using 1
      simp only [F2OP008.assemble_configurationStart]
      rfl
    _ = ∫ Y, ∫ x, observable N U a g x ∂K Y ∂Paths.configurationLebesgue N := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun Y =>
        (observable_bridge_integral N U a hU β g (Fix2.OP.configurationStart X) Y).symm)
    _ = ∫ x, observable N U a g x ∂(Paths.configurationLebesgue N).bind K :=
      (FOX013.integral_bind _ K hK _ hi).symm
    _ = _ := by
      change (∫ x, observable N U a g x ∂(Paths.configurationLebesgue N).bind
        (fun Y => Paths.euclideanBridge N β (Fix2.OP.configurationStart X) Y)) = _
      rw [SLW015.motion_from_bridges, integral_map hm.aemeasurable
        (observable_measurable N U a hU g hg).aestronglyMeasurable]
      rfl

theorem labelled_mul_integrable (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (g : Ambient N → ℂ) (hg : Integrable g (ambientLaw N))
    (X : Ambient N) (σ : Equiv.Perm (Fin N)) :
    Integrable (fun Y => ((labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ) * g Y)
      (ambientLaw N) := by
  have hm : AEStronglyMeasurable (fun Y =>
      ((labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ)) (ambientLaw N) :=
    (Complex.measurable_ofReal.comp ((labelledMass_measurable N U a hU β).comp
      (measurable_const.prodMk (OPW010.permutation σ).continuous.measurable)).ennreal_toReal).aestronglyMeasurable
  have hb : ∀ᵐ Y ∂ambientLaw N,
      ‖((labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ)‖ ≤
        (Paths.endpointWeight N β 0 0).toReal := by
    apply Filter.Eventually.of_forall
    intro Y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (PATH005.endpoint_weight_ne_top N β 0 0)
      (PATH005.euclidean_bridge_le N β _ _ _)
  simpa only [mul_comm] using hg.mul_bdd hm hb

theorem bose_kernel_expansion (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) :
    Fix2.OP.containerKernel N U a β.val X Y =
      (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        ((labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ) := by
  rw [Fix2.OP.containerKernel, dite_eq_left β.property]
  change (((N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ) = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun σ _ => labelledMass_finite N U a β X (ambientPermute σ Y))]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]

theorem bose_integral_eq_motionAverage (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (g : Ambient N → ℂ) (hg : Integrable g (ambientLaw N))
    (hgm : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hgC : ∀ X, ‖g X‖ ≤ C)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) Y, g (ambientPermute σ Y) = g Y) (X : Ambient N) :
    (∫ Y, Fix2.OP.containerKernel N U a β.val X Y * g Y ∂ambientLaw N) =
      motionAverage N U a β.val g X := by
  have hp (σ : Equiv.Perm (Fin N)) :
      (∫ Y, ((labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ) * g Y
        ∂ambientLaw N) = ∫ Y, (labelledMass N U a β X Y).toReal * g Y ∂ambientLaw N := by
    calc
      _ = ∫ Y, ((labelledMass N U a β X (ambientPermute σ Y)).toReal : ℂ) *
          g (ambientPermute σ Y) ∂ambientLaw N := by simp_rw [hsym]
      _ = _ := (OPW010.permutation_preserves σ).integral_comp
        (OPW010.permutation σ).toHomeomorph.measurableEmbedding
          (fun Y => ((labelledMass N U a β X Y).toReal : ℂ) * g Y)
  simp_rw [bose_kernel_expansion, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ => labelled_mul_integrable N U a hU β g hg X σ)]
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]
  exact labelled_integral_eq_motionAverage N U a hU β g hgm C hC hgC X

end SFLean.Full.W.CC01.CFK

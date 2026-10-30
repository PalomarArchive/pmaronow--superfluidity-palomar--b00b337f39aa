module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.RESID319.Maps
public import SFLean.W.SDX026.Transfer

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID5.Path
open SFLean.Full.Challenge.V2.L2Correspondence

 theorem adjoint_zeroExtension_eq_restriction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (hA : MeasurableSet A) (f : Lp ℂ 2 μ) :
    (zeroExtensionIsometry μ A hA).toContinuousLinearMap.adjoint f = restriction μ A f := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, A.indicator (fun y => inner ℂ (v y) (f y)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [zeroExtension_coe μ A hA v] with x hx
      change inner ℂ (zeroExtension μ A hA v x) (f x) = _
      rw [hx]
      by_cases h : x ∈ A <;> simp [h]
    _ = ∫ x, inner ℂ (v x) (f x) ∂μ.restrict A := integral_indicator hA
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [restriction_coe μ A f] with x hx
      rw [hx]

open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem labelledRestriction_eq (q : SUPT.Job) (J : ℕ)
    (f : Scalar (energy q).geometry J) :
    labelledRestriction q J f = restriction (labelledGeometry q J).law
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
      (THW003.scalarTransport J (SUPT.length q) f) := by
  let A := Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  let μ := (labelledGeometry q J).law
  let hA := labelledAllowed_measurable q J
  let T := THW003.scalarTransport J (SUPT.length q)
  apply ext_inner_left ℂ
  intro v
  rw [← adjoint_zeroExtension_eq_restriction μ A hA (T f)]
  change inner ℂ v ((labelledExtension q J).toContinuousLinearMap.adjoint f) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (T.symm (zeroExtension μ A hA v)) f = _
  rw [← T.inner_map_map (T.symm (zeroExtension μ A hA v)) f]
  simp
  rfl

theorem labelledRestriction_coe (q : SUPT.Job) (J : ℕ)
    (f : Scalar (energy q).geometry J) :
    labelledRestriction q J f =ᵐ[(labelledGeometry q J).law.restrict
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))]
      fun X => f (OAI.HardSphere.representative J (SUPT.length q) X) := by
  rw [labelledRestriction_eq]
  exact (restriction_coe _ _ _).trans
    ((Lp.coeFn_compMeasurePreserving f (THW003.representative_preserving J (SUPT.length q))).filter_mono
      (ae_mono Measure.restrict_le_self))

end SFLean.Full.W.RESID5.Path

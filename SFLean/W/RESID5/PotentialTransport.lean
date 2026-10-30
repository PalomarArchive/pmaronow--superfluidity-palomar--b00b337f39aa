module

public import SFLean.W.RESID310.Carrier
public import SFLean.W.RESID311.Coordinates
public import SFLean.W.RESID406.Potential
public import SFLean.Full.Contrib.RESID406.Transport
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID5

 theorem supported_potential_integral {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (S : Set Y)
    (e : X → Y) (he : MeasurableEmbedding e) (hp : MeasurePreserving e μ (ν.restrict S))
    (f : X → ℂ) (F : Y → ℂ) (hf : (fun x => F (e x)) =ᵐ[μ] f)
    (hs : ∀ᵐ y ∂ν, y ∉ S → F y = 0) (V : Y → ℝ)
    (_hi : Integrable (fun y => V y * ‖F y‖ ^ 2) ν) :
    (∫ y, V y * ‖F y‖ ^ 2 ∂ν) = ∫ x, V (e x) * ‖f x‖ ^ 2 ∂μ := by
  have hz : ∀ᵐ y ∂ν, y ∉ S → V y * ‖F y‖ ^ 2 = 0 := by
    filter_upwards [hs] with y hy hnot
    simp [hy hnot]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz, ← hp.integral_comp he]
  exact integral_congr_ae (hf.mono fun x hx => by
    change F (e x) = f x at hx
    change V (e x) * ‖F (e x)‖ ^ 2 = V (e x) * ‖f x‖ ^ 2
    rw [hx])

open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib

 theorem EuclideanWeightedFormStatement_holds :
    RESID406.EuclideanWeightedFormStatement := by
  intro a ha U hgeo W hW σ z
  let T := SFLean.Full.W.RESID310.extendL2 a ha U hgeo σ
  let μ := CMM08.sectorLaw a σ
  let ν := BHYP.euclideanLaw (Direction a.q.N)
  let B : Start a.q.N → ℝ := fun X => ∑ i, W (X i)
  have hB : Measurable B := Finset.measurable_sum _ fun i _ =>
    hW.1.comp (measurable_pi_apply i)
  have hb : ∀ X, |B X| ≤ (a.q.N : ℝ) := by
    intro X
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (hW.2.1 (X i)).1)]
    calc
      _ ≤ ∑ _i : Fin a.q.N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hW.2.1 (X i)).2
      _ = _ := by simp
  have hn : Integrable (fun X => ‖z none X‖ ^ 2) μ :=
    (Lp.memLp (z none)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hi := hn.bdd_mul hB.aestronglyMeasurable (Eventually.of_forall hb)
  have hsource : Integrable (fun x => RESID406.euclideanPotential a W σ x *
      ‖T (z none) x‖ ^ 2) ν :=
    ((Lp.memLp (T (z none))).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul
      (SFLean.Full.W.RESID406.euclideanPotential_measurable a W hW σ).aestronglyMeasurable
      (Eventually.of_forall fun x => SFLean.Full.W.RESID406.potential_bound a W hW σ
        (SFLean.Full.W.RESID310.unflatten a.q.N x))
  have hv := supported_potential_integral μ ν (SFLean.Full.W.RESID310.flatAllowed a σ)
    (SFLean.Full.W.RESID310.flatten a.q.N)
    (SFLean.Full.W.RESID310.flattenMeasurable a.q.N).measurableEmbedding
    (SFLean.Full.W.RESID310.flatten_restrict_preserving a ha U hgeo σ)
    (z none) (T (z none)) (SFLean.Full.W.RESID310.extendL2_coe_flatten a ha U hgeo σ _)
    (SFLean.Full.W.RESID310.extendL2_supported a ha U hgeo σ _)
    (RESID406.euclideanPotential a W σ) hsource
  have hv' : (∫ x, RESID406.euclideanPotential a W σ x * ‖T (z none) x‖ ^ 2 ∂ν) =
      sectorGap a.geometry σ * ‖z none‖ ^ 2 - ∫ X, B X * ‖z none X‖ ^ 2 ∂μ := by
    rw [hv]
    simp only [RESID406.euclideanPotential, RESID406.potential,
      SFLean.Full.W.RESID310.flatten, SFLean.Full.W.RESID310.unflatten,
      ContinuousLinearEquiv.apply_symm_apply, sub_mul]
    rw [integral_sub (hn.const_mul _) hi, integral_const_mul,
      SFLean.Full.W.WSFK01.integral_norm_sq]
  unfold BHYP.scalarForm RESID313.weightedSectorForm CMM08.sectorForm
  change (∑ p, SFLean.Full.W.WSFK.flatRates σ p * ‖T (z (some p))‖ ^ 2) +
    (∫ x, RESID406.euclideanPotential a W σ x * ‖T (z none) x‖ ^ 2 ∂ν) = _
  rw [hv']
  simp only [T, SFLean.Full.W.RESID310.extendL2_norm]
  rw [Fintype.sum_prod_type]
  have hs : (∑ i, ∑ c, SFLean.Full.W.WSFK.flatRates σ (i,c) * ‖z (some (i,c))‖ ^ 2) =
      ∑ i, kineticCoefficient 3 σ i * ∑ c, ‖z (some (i,c))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    rfl
  rw [hs]
  dsimp only [μ, B, CMM24.sectorLaw, CMM08.sectorLaw]
  ring

 theorem PeriodicWeightedFormStatement_holds :
    RESID406.PeriodicWeightedFormStatement := by
  intro a ha L hgeo W hW σ z
  let T := SFLean.Full.W.RESID311.extendL2 a ha L hgeo σ
  let μ := CMM08.sectorLaw a σ
  let ν := BHYP.periodicLaw (Direction a.q.N) L
  let G := RESID311.allowed a L σ
  let r := RESID311.representative a.q.N L
  let B : Start a.q.N → ℝ := fun X => ∑ i, W (X i)
  have hB : Measurable B := Finset.measurable_sum _ fun i _ =>
    hW.1.comp (measurable_pi_apply i)
  have hb : ∀ X, |B X| ≤ (a.q.N : ℝ) := by
    intro X
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (hW.2.1 (X i)).1)]
    calc
      _ ≤ ∑ _i : Fin a.q.N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hW.2.1 (X i)).2
      _ = _ := by simp
  have hn : Integrable (fun X => ‖z none X‖ ^ 2) μ :=
    (Lp.memLp (z none)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hi := hn.bdd_mul hB.aestronglyMeasurable (Eventually.of_forall hb)
  let F := fun x => RESID406.periodicPotential a W L σ x * ‖T (z none) x‖ ^ 2
  have hs : ∀ᵐ x ∂ν, x ∉ G → F x = 0 := by
    filter_upwards [SFLean.Full.W.RESID311.extendL2_supported a ha L hgeo σ (z none)] with x hx hxG
    simp only [F, T, hx hxG, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hemb : MeasurableEmbedding r := by
    apply (SFLean.Full.W.RESID311.representative_preserving a.q.N L).measurable.measurableEmbedding
    intro x y hxy
    have h := congrArg (RESID311.project a.q.N L) hxy
    simpa only [r, RESID311.project_representative] using h
  have heq : F =ᵐ[ν.restrict G]
      (fun x => RESID406.potential a W σ (r x) * ‖z none (r x)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae (SFLean.Full.W.RESID311.extendL2_coe a ha L hgeo σ (z none)),
      ae_restrict_mem (SFLean.Full.W.RESID311.allowed_measurable a ha L hgeo σ)] with x hx hxG
    change RESID406.periodicPotential a W L σ x * ‖T (z none) x‖ ^ 2 = _
    rw [hx, indicator_of_mem hxG]
    rfl
  have hrep : (∫ x, RESID406.potential a W σ (r x) * ‖z none (r x)‖ ^ 2 ∂ν.restrict G) =
      ∫ X, RESID406.potential a W σ X * ‖z none X‖ ^ 2 ∂μ :=
    (SFLean.Full.W.RESID311.representative_restrict_preserving a ha L hgeo σ).integral_comp hemb
      (fun X => RESID406.potential a W σ X * ‖z none X‖ ^ 2)
  have hv : (∫ x, F x ∂ν) =
      sectorGap a.geometry σ * ‖z none‖ ^ 2 - ∫ X, B X * ‖z none X‖ ^ 2 ∂μ := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hs, integral_congr_ae heq, hrep]
    simp_rw [RESID406.potential, sub_mul]
    rw [integral_sub (hn.const_mul _) hi, integral_const_mul,
      SFLean.Full.W.WSFK01.integral_norm_sq]
  unfold BHYP.scalarForm RESID313.weightedSectorForm CMM08.sectorForm
  change (∑ p, RESID311.rates σ p * ‖T (z (some p))‖ ^ 2) + (∫ x, F x ∂ν) = _
  rw [hv]
  simp only [T, SFLean.Full.W.RESID311.extendL2_norm]
  rw [Fintype.sum_prod_type]
  have hsum : (∑ i, ∑ c, RESID311.rates σ (i,c) * ‖z (some (i,c))‖ ^ 2) =
      ∑ i, kineticCoefficient 3 σ i * ∑ c, ‖z (some (i,c))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    rfl
  rw [hsum]
  dsimp only [μ, B, CMM24.sectorLaw, CMM08.sectorLaw]
  ring

end SFLean.Full.W.RESID5

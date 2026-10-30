module

public import SFLean.W.AMM20.Bounds
public import SFLean.W.F2SAN002.Exponential
public import SFLean.W.SDX040.SymmetricColorRestriction

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.AMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM20
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3)

theorem totalLog_memLp (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    MemLp (fun X => (totalColorLog a.pathJob.geometry X : ℂ)) ∞
      (a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ)) := by
  obtain ⟨C, hC⟩ := SDX005.totalColorLog_bounded _ (path_colorBounds a ha)
  apply memLp_top_of_bound
    ((SDX005.totalColorLog_measurable _
      (path_colorBounds a ha)).complex_ofReal.aestronglyMeasurable) C
  exact .of_forall fun X => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC X

def sectorLog (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ :=
  SDX005.l2Multiplier _ _ (totalLog_memLp a ha σ)

theorem sectorLog_formula (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (f : SectorSpace a.pathJob.geometry σ) :
    ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
      sectorLog a ha σ f X = (totalColorLog a.pathJob.geometry X : ℂ) * f X :=
  SDX005.l2Multiplier_formula _ _ _ _

theorem gradientValue_memLp (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    MemLp (fun X => (gradientValue a X : ℂ)) ∞
      (a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ)) := by
  obtain ⟨L, hL⟩ := colorLog_lipschitz a ha
  rw [colorLog_eq] at hL
  have hm : Measurable (gradientValue a) := by
    unfold gradientValue
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((((measurable_fderiv ℝ _).comp (measurable_pi_apply i)).norm).pow_const 2)
  apply memLp_top_of_bound hm.complex_ofReal.aestronglyMeasurable
    ((a.q.N : ℝ) * (3 * (L : ℝ) ^ 2))
  apply Filter.Eventually.of_forall
  intro X
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by norm_num) (sq_nonneg _))]
  calc
    _ ≤ ∑ _i : Fin a.q.N, 3 * (L : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hL) 2)
        (by norm_num)
    _ = _ := by simp

def sectorGradient (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ :=
  SDX005.l2Multiplier _ _ (gradientValue_memLp a ha σ)

theorem sectorGradient_formula (a : Application) (ha : a.Valid) :
    SectorGradientFieldFormula a.pathJob.geometry 3 (coordinateDerivative a)
      (sectorGradient a ha) := by
  intro σ f
  filter_upwards [SDX005.l2Multiplier_formula _ _ (gradientValue_memLp a ha σ) f]
    with X hX
  change sectorGradient a ha σ f X = (gradientValue a X : ℂ) * f X at hX
  exact hX.trans (congrArg (fun r : ℝ => (r : ℂ) * f X) (gradientValue_eq a X))

theorem sectorExponential_formula (a : Application) (ha : a.Valid) :
    SectorExponentialFormula a.pathJob.geometry (sectorLog a ha) := by
  intro σ t f
  have ht : ∀ g : SectorSpace a.pathJob.geometry σ,
      ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
      (((t : ℂ) • sectorLog a ha σ) g) X =
        ((t : ℂ) * (totalColorLog a.pathJob.geometry X : ℂ)) * g X := by
    intro g
    filter_upwards [Lp.coeFn_smul (t : ℂ) (sectorLog a ha σ g),
      sectorLog_formula a ha σ g] with X hs hg
    change ((t : ℂ) • (sectorLog a ha σ g)) X = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, hg]
    ring
  filter_upwards [F2SAN002.lp_exponential_formula ((t : ℂ) • sectorLog a ha σ)
    (fun X => (t : ℂ) * (totalColorLog a.pathJob.geometry X : ℂ)) ht f] with X hX
  simpa only [multiplier, ← Complex.ofReal_mul, Complex.ofReal_exp] using hX

def sectorInclusion (a : Application) (σ : Assignment a.q.N (a.nstar + 1)) :
    Colored a →L[ℂ] SectorSpace a.pathJob.geometry σ :=
  (PiLp.proj 2 _ σ).comp (colorInclusion a).toContinuousLinearMap

theorem sectorLog_intertwines (a : Application) (ha : a.Valid) (M : ColorMaps a)
    (hM : MapsLinked a M) (σ : Assignment a.q.N (a.nstar + 1)) :
    (sectorInclusion a σ).comp M.A = (sectorLog a ha σ).comp (sectorInclusion a σ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [hM.2.2.2.2 f σ,
    sectorLog_formula a ha σ (sectorInclusion a σ f)] with X hM' hA
  exact hM'.trans hA.symm

theorem sectorMultiplier_intertwines (a : Application) (ha : a.Valid) (M : ColorMaps a)
    (hM : MapsLinked a M) (t : ℝ) (f : Colored a)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    colorInclusion a (multiplier M.A t f) σ =
      multiplier (sectorLog a ha σ) t (colorInclusion a f σ) := by
  have hs : (sectorInclusion a σ).comp ((t : ℂ) • M.A) =
      ((t : ℂ) • sectorLog a ha σ).comp (sectorInclusion a σ) := by
    apply ContinuousLinearMap.ext
    intro g
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]
      using congrArg (fun T : Colored a →L[ℂ] SectorSpace a.pathJob.geometry σ =>
        (t : ℂ) • T g) (sectorLog_intertwines a ha M hM σ)
  exact congrArg (fun T : Colored a →L[ℂ] SectorSpace a.pathJob.geometry σ => T f)
    (SDX040.exp_intertwining _ _ _ hs)

theorem sectorGradient_intertwines (a : Application) (ha : a.Valid)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G)
    (f : Colored a) (σ : Assignment a.q.N (a.nstar + 1)) :
    colorInclusion a (G f) σ = sectorGradient a ha σ (colorInclusion a f σ) := by
  apply Lp.ext
  filter_upwards [hG.2 f σ,
    SDX005.l2Multiplier_formula _ _ (gradientValue_memLp a ha σ) (colorInclusion a f σ)]
    with X hG' hfield
  exact hG'.trans hfield.symm

end SFLean.Full.W.AMM20

module

public import SFLean.W.RESID414S.Forms
public import SFLean.W.RESID414S.Bridges
public import SFLean.W.RESID5.Path.Bridge
public import SFLean.W.AMM29.Measurable

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Contrib
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

def nativeSurvival (a : AMM.Application) (σ : Assignment a.q.N (a.nstar + 1)) :
    Set (Fin a.q.N → ContainerPath 1) :=
  {w | ∀ v : Time, (fun i => Thermal.Slab.canonical (SUPT.native a.q).geometry
    (w i v 0)) ∈ colorAllowed a.pathJob.geometry σ}

def nativeWeight (a : AMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) :
    (Fin a.q.N → ContainerPath 1) → ℝ≥0∞ :=
  (nativeSurvival a σ).indicator (fun w => ENNReal.ofReal
    (Real.exp (t.val * Thermal.Slab.timePotential W (F2SAN005.assemblePaths a.q.N w))))

theorem nativeSurvival_measurable (a : AMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) : MeasurableSet (nativeSurvival a σ) :=
  F2SAN005.measurable_colorSurvival a.pathJob ha.2.2 σ

theorem nativeWeight_measurable (a : AMM.Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1))
    (t : Duration) : Measurable (nativeWeight a W σ t) :=
  ((measurable_const.mul
    (AMM29.measurable_timePotential a.q.N W hW.1 hW.2.1)).exp.ennreal_ofReal).indicator
      (nativeSurvival_measurable a ha σ)

theorem mixedFieldKernel_integral (a : AMM.Application) (ha : a.Valid)
    (W : R3 → ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Start a.q.N) :
    AMM.mixedFieldKernel a W t.val σ X Y =
      ENNReal.ofReal (Real.exp (-t.val * sectorGap a.pathJob.geometry σ)) *
        ∫⁻ w, nativeWeight a W σ t w
          ∂Measure.pi (fun i : Fin a.q.N => Thermal.Slab.freeBridge (SUPT.native a.q).geometry 1
            (kineticCoefficient 3 σ i * t.val) (fun _ => X i) (fun _ => Y i)) := by
  unfold nativeWeight
  rw [lintegral_indicator (nativeSurvival_measurable a ha σ)]
  rfl

theorem projected_weight (a : AMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (x : ContainerPath a.q.N) :
    ENNReal.ofReal (WSFK.pathWeight (quotientGeometry a) σ (quotientPotential a W) t
      (projectedPath a.q.N (SUPT.length a.q) x)) =
    ENNReal.ofReal (Real.exp (-t.val * sectorGap a.pathJob.geometry σ)) *
      nativeWeight a W σ t (F2SAN005.splitPaths a.q.N x) := by
  have hs : (∀ v, projectedPath a.q.N (SUPT.length a.q) x v ∈
      colorAllowed (quotientGeometry a) σ) ↔
      F2SAN005.splitPaths a.q.N x ∈ nativeSurvival a σ := by
    apply forall_congr'
    intro v
    rfl
  have ht := RESID5.Path.projected_pathPotential a.q a.q.N W hW x
  change SUPT.pathPotential (quotientPotential a W)
    (projectedPath a.q.N (SUPT.length a.q) x) = -Thermal.Slab.timePotential W x at ht
  unfold WSFK.pathWeight nativeWeight
  by_cases hx : F2SAN005.splitPaths a.q.N x ∈ nativeSurvival a σ
  · rw [if_pos (hs.mpr hx), indicator_of_mem hx,
      F2SAN005.assemble_splitPaths, ht, quotient_gap]
    have he : -t.val * (sectorGap a.pathJob.geometry σ + -Thermal.Slab.timePotential W x) =
        -t.val * sectorGap a.pathJob.geometry σ + t.val * Thermal.Slab.timePotential W x := by ring
    rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [if_neg (fun h => hx (hs.mp h)), indicator_of_notMem hx,
      ENNReal.ofReal_zero, mul_zero]

theorem colorPathKernel_eq_native (a : AMM.Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Configuration a.q.N (SUPT.length a.q)) :
    SUPT.colorPathKernel (SUPT.length a.q) (quotientGeometry a) σ (quotientPotential a W) t X Y =
      AMM.mixedFieldKernel a W t.val σ
        (representative a.q.N (SUPT.length a.q) X)
        (representative a.q.N (SUPT.length a.q) Y) := by
  let S : Set (ConfigurationPath a.q.N (SUPT.length a.q)) :=
    {x | ∀ s, x s ∈ colorAllowed (quotientGeometry a) σ}
  have hs : MeasurableSet S := by
    simpa only [S, range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Time)
        (WSFK.colorAllowed_open (quotientGeometry a) (quotient_geometric a) σ)).measurableSet
  have he : (fun x : ConfigurationPath a.q.N (SUPT.length a.q) =>
      S.indicator (fun x => ENNReal.ofReal (Real.exp (-t.val *
        (sectorGap (quotientGeometry a) σ + SUPT.pathPotential (quotientPotential a W) x)))) x) =
      fun x => ENNReal.ofReal (WSFK.pathWeight (quotientGeometry a) σ
        (quotientPotential a W) t x) := by
    funext x
    by_cases hx : x ∈ S
    · have hx' : ∀ s, x s ∈ colorAllowed (quotientGeometry a) σ := hx
      simp only [indicator_of_mem hx, WSFK.pathWeight, if_pos hx']
    · have hx' : ¬∀ s, x s ∈ colorAllowed (quotientGeometry a) σ := hx
      simp only [indicator_of_notMem hx, WSFK.pathWeight, if_neg hx', ENNReal.ofReal_zero]
  unfold SUPT.colorPathKernel
  rw [← lintegral_indicator hs, he, SUPT.mixedTorusBridge, lintegral_sum_measure]
  rw [mixedFieldKernel_integral a ha W σ t,
    native_product_bridge a σ t, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [lintegral_map
    (WSFK.pathWeight_measurable (quotientGeometry a) (quotient_geometric a) σ
      (quotientPotential a W) (quotientPotential_measurable a W hW.1) t).ennreal_ofReal
    (WSFK.measurable_projectedPath a.q.N (SUPT.length a.q))]
  change (∫⁻ x, ENNReal.ofReal (WSFK.pathWeight (quotientGeometry a) σ
      (quotientPotential a W) t (projectedPath a.q.N (SUPT.length a.q) x)) ∂_) =
    _ * ∫⁻ w, nativeWeight a W σ t w ∂_
  rw [lintegral_map (nativeWeight_measurable a ha W hW σ t)
    (F2SAN005.continuous_splitPaths a.q.N).measurable]
  simp_rw [projected_weight a W hW σ t]
  exact lintegral_const_mul _ ((nativeWeight_measurable a ha W hW σ t).comp
    (F2SAN005.continuous_splitPaths a.q.N).measurable)

end SFLean.Full.W.RESID414S

module

public import SFLean.W.RESID310.BridgeProducts
public import SFLean.W.F2SAN005.SectorSplit

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.Contrib.CMM08

def noiseSurvival (a : Contrib.CMM.Application) (σ : Assignment a.q.N (a.nstar + 1))
    (t : Duration) (X Y : Start a.q.N) : Set (Direction a.q.N → Noise) :=
  {w | ∀ s : Time, mixedPaths a.q.N t (colorCoefficients σ) X Y w s ∈
    colorAllowed a.geometry σ}

theorem noiseSurvival_measurable (a : Contrib.CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    MeasurableSet (noiseSurvival a σ t X Y) := by
  have hs : MeasurableSet {w : ContainerPath a.q.N | ∀ s, w s ∈ colorAllowed a.geometry σ} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Time)
        (AMM18.native_colorAllowed_open a ha σ)).measurableSet
  exact hs.preimage (WSFK.measurable_mixedPaths a.q.N t _ X Y)

theorem native_sector_mass (a : Contrib.CMM.Application) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    a.sectorENN t.val σ X Y =
      ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
      (ENNReal.ofReal (Contrib.BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
        (flatten a.q.N X) (flatten a.q.N Y)) *
      independentNoise a.q.N (noiseSurvival a σ t X Y)) := by
  let S : Set (Fin a.q.N → ContainerPath 1) :=
    {w | ∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry (w i u 0)) ∈
      colorAllowed a.geometry σ}
  have hS : MeasurableSet S := F2SAN005.measurable_colorSurvival a ha σ
  have hpre : MeasurableSet (F2SAN005.splitPaths a.q.N ⁻¹' S) :=
    hS.preimage (F2SAN005.continuous_splitPaths a.q.N).measurable
  change ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
    (Measure.pi (fun i : Fin a.q.N => Thermal.Slab.freeBridge a.q.geometry 1
      (kineticCoefficient 3 σ i * t.val) (fun _ => X i) (fun _ => Y i))) S = _
  rw [native_product_bridge a U hgeo σ t X Y,
    Measure.map_apply (F2SAN005.continuous_splitPaths a.q.N).measurable hS]
  unfold mixedEuclideanBridge
  rw [Measure.smul_apply, Measure.map_apply (WSFK.measurable_mixedPaths a.q.N t _ X Y) hpre]
  rw [show ENNReal.ofReal (Contrib.BHYP.gaussianDensity (Direction a.q.N)
    (WSFK.flatRates σ) t (flatten a.q.N X) (flatten a.q.N Y)) =
    ∏ i, ENNReal.ofReal (Challenge.V2.Stiffness.Paths.heatDensity
      ⟨t.val * colorCoefficients σ i, mul_pos t.property (colorCoefficients_pos σ i)⟩
        (Y i - X i)) from WSFK.gaussianDensity_ofReal σ t X Y]
  congr 2
  apply congrArg (independentNoise a.q.N)
  ext w
  change (∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry
    (F2SAN005.splitPaths a.q.N (mixedPaths a.q.N t (colorCoefficients σ) X Y w) i u 0)) ∈
      colorAllowed a.geometry σ) ↔ _
  rw [hgeo]
  rfl

theorem timeLaw_univ : Fix2.OP.timeLaw univ = 1 := by
  rw [Fix2.OP.timeLaw, Measure.map_apply (by unfold Fix2.OP.clampTime; fun_prop)
    MeasurableSet.univ, preimage_univ]
  exact WSFK.unitTimeLaw_univ

theorem constant_pathWeight (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N)
    (w : Direction a.q.N → Noise) :
    Contrib.BHYP.pathWeight (flatAllowed a σ) (fun _ => sectorGap a.geometry σ) t
      (Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (flatten a.q.N X) (flatten a.q.N Y) w) =
    (noiseSurvival a σ t X Y).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w := by
  have heq : (∀ s, Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
      (flatten a.q.N X) (flatten a.q.N Y) w s ∈ flatAllowed a σ) ↔
      w ∈ noiseSurvival a σ t X Y := by
    simp only [flatAllowed, mem_preimage, bridgePoint_unflatten, noiseSurvival, mem_ofPred_eq]
  unfold Contrib.BHYP.pathWeight
  simp only [integral_const, measureReal_def, timeLaw_univ, ENNReal.toReal_one, one_smul]
  split_ifs with h
  · rw [indicator_of_mem (heq.mp h)]
  · rw [indicator_of_notMem (fun hw => h (heq.mpr hw))]

theorem euclideanKernel_eq_sector (a : Contrib.CMM.Application) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    Contrib.BHYP.euclideanKernel (Direction a.q.N) (WSFK.flatRates σ)
      (flatAllowed a σ) (fun _ => sectorGap a.geometry σ) t
        (flatten a.q.N X) (flatten a.q.N Y) = sectorKernel a σ t X Y := by
  have heq : (fun w => Contrib.BHYP.pathWeight (flatAllowed a σ)
      (fun _ => sectorGap a.geometry σ) t
      (Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (flatten a.q.N X) (flatten a.q.N Y) w)) =
      (noiseSurvival a σ t X Y).indicator (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) :=
    funext (constant_pathWeight a σ t X Y)
  have hS := noiseSurvival_measurable a ha σ t X Y
  have hi : Integrable ((noiseSurvival a σ t X Y).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ))) (independentNoise a.q.N) := by
    let : IsProbabilityMeasure (independentNoise a.q.N) := by
      unfold independentNoise noiseLaw
      infer_instance
    exact (integrable_const _).indicator hS
  have hn : ∀ w, 0 ≤ (noiseSurvival a σ t X Y).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w := by
    intro w
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) w
  have hmass := native_sector_mass a ha U hgeo σ t X Y
  have hnonneg : 0 ≤ Contrib.BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
      (flatten a.q.N X) (flatten a.q.N Y) := WSFK.gaussianDensity_nonneg σ t X Y
  have hreal : ENNReal.ofReal
      (Contrib.BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
        (flatten a.q.N X) (flatten a.q.N Y) *
      ∫ w, (noiseSurvival a σ t X Y).indicator
        (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w ∂independentNoise a.q.N) =
      a.sectorENN t.val σ X Y := by
    rw [ENNReal.ofReal_mul hnonneg, ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall hn)]
    have hind : (fun w => ENNReal.ofReal ((noiseSurvival a σ t X Y).indicator
        (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w)) =
        (noiseSurvival a σ t X Y).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ))) := by
      funext w
      by_cases hw : w ∈ noiseSurvival a σ t X Y <;> simp [hw]
    rw [hind, lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, hmass]
    ac_rfl
  unfold Contrib.BHYP.euclideanKernel
  rw [heq]
  change (((Contrib.BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
    (flatten a.q.N X) (flatten a.q.N Y) * ∫ w, (noiseSurvival a σ t X Y).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w ∂independentNoise a.q.N) : ℝ) : ℂ) =
      ((a.sectorENN t.val σ X Y).toReal : ℂ)
  rw [← hreal, ENNReal.toReal_ofReal (mul_nonneg hnonneg (integral_nonneg hn))]

end SFLean.Full.W.RESID310

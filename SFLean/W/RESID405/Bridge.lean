module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.RESID310.BridgeKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID405
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

 def survival (a : Contrib.CMM.Application) (σ : Assignment a.q.N (a.nstar + 1))
    (t : Duration) (X Y : Start a.q.N) : Set (Direction a.q.N → Noise) :=
  {w | ∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry
    (mixedPaths a.q.N t (colorCoefficients σ) X Y w u i)) ∈ colorAllowed a.geometry σ}

 theorem survival_measurable (a : Contrib.CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    MeasurableSet (survival a σ t X Y) := by
  have hs := F2SAN005.measurable_colorSurvival a ha σ
  exact hs.preimage ((F2SAN005.continuous_splitPaths a.q.N).measurable.comp
    (WSFK.measurable_mixedPaths a.q.N t _ X Y))

 theorem lift_product (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N)
    (k : Sector a.q.N) :
    RESID311.liftedSectorMass a L σ t X Y k =
      ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
      (ENNReal.ofReal (Contrib.BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart (liftedEndpoint a.q.N L Y k))) *
        independentNoise a.q.N (survival a σ t X (liftedEndpoint a.q.N L Y k))) := by
  let Z := liftedEndpoint a.q.N L Y k
  let S : Set (Fin a.q.N → ContainerPath 1) :=
    {w | ∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry (w i u 0)) ∈
      colorAllowed a.geometry σ}
  have hs : MeasurableSet S := F2SAN005.measurable_colorSurvival a ha σ
  have hp : (Measure.pi (fun i : Fin a.q.N => euclideanBridge 1
      (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val)) (fun _ => X i)
      (liftedEndpoint 1 L (fun _ => Y i) (fun _ => k i)))) =
      (mixedEuclideanBridge a.q.N t (colorCoefficients σ) (colorCoefficients_pos σ) X Z).map
        (F2SAN005.splitPaths a.q.N) := by
    rw [RESID310.split_mixed_bridge]
    apply congrArg Measure.pi
    funext i
    congr 1
    · apply Subtype.ext
      have hpos : 0 < kineticCoefficient 3 σ i * t.val :=
        mul_pos (colorCoefficients_pos σ i) t.property
      change (if 0 < kineticCoefficient 3 σ i * t.val then
        kineticCoefficient 3 σ i * t.val else 1) = t.val * colorCoefficients σ i
      simp only [hpos, ite_true]
      exact mul_comm _ _
  unfold RESID311.liftedSectorMass
  change _ * (Measure.pi _) S = _
  rw [hp, Measure.map_apply (F2SAN005.continuous_splitPaths a.q.N).measurable hs]
  unfold mixedEuclideanBridge
  rw [Measure.smul_apply, Measure.map_apply (WSFK.measurable_mixedPaths a.q.N t _ X Z)
    (hs.preimage (F2SAN005.continuous_splitPaths a.q.N).measurable)]
  rw [WSFK.gaussianDensity_ofReal]
  rfl

 theorem constant_weight (a : Contrib.CMM.Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))
    (t : Duration) (X Y : Start a.q.N) (w : Direction a.q.N → Noise) :
    Contrib.BHYP.pathWeight (Contrib.RESID311.allowed a L σ)
      (fun _ => sectorGap a.geometry σ) t
      (fun u => Contrib.BHYP.periodicProject (Direction a.q.N) L
        (fun p => Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
          (WSFK.flatStart X) (WSFK.flatStart Y) w u p)) =
    (survival a σ t X Y).indicator (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w := by
  have heq : (∀ u, Contrib.BHYP.periodicProject (Direction a.q.N) L
      (fun p => Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart Y) w u p) ∈ Contrib.RESID311.allowed a L σ) ↔
      w ∈ survival a σ t X Y := by
    simp only [Contrib.RESID311.allowed, mem_preimage, survival, mem_ofPred_eq]
    apply forall_congr'
    intro u
    have hx : Contrib.RESID311.representative a.q.N L
        (Contrib.BHYP.periodicProject (Direction a.q.N) L (fun p =>
          Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
            (WSFK.flatStart X) (WSFK.flatStart Y) w u p)) =
        (fun i => Thermal.Slab.canonical a.q.geometry
          (mixedPaths a.q.N t (colorCoefficients σ) X Y w u i)) := by
      rw [hgeo]
      funext i
      ext c
      change (QuotientAddGroup.equivIcoMod L.property 0
        ((Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
          (WSFK.flatStart X) (WSFK.flatStart Y) w u (i,c) : ℝ) : AddCircle L.val)).val =
        (QuotientAddGroup.equivIcoMod L.property 0
          (((mixedPaths a.q.N t (colorCoefficients σ) X Y w u i) c : ℝ) : AddCircle L.val)).val
      rw [WSFK.mixed_bridgePoint σ t X Y w u i c]
    rw [hx]
  unfold Contrib.BHYP.pathWeight
  simp only [integral_const, measureReal_def, RESID310.timeLaw_univ, ENNReal.toReal_one, one_smul]
  split_ifs with h
  · rw [indicator_of_mem (heq.mp h)]
  · rw [indicator_of_notMem (fun hw => h (heq.mpr hw))]

 theorem PeriodicLiftMassStatement_holds : Contrib.RESID4.PeriodicLiftMassStatement := by
  intro a ha L hgeo σ t X Y k
  let Z := liftedEndpoint a.q.N L Y k
  have hS := survival_measurable a ha σ t X Z
  have hi : Integrable ((survival a σ t X Z).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ))) (independentNoise a.q.N) := by
    let : IsProbabilityMeasure (independentNoise a.q.N) := by unfold independentNoise noiseLaw; infer_instance
    exact (integrable_const _).indicator hS
  have hn : ∀ w, 0 ≤ (survival a σ t X Z).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w := by
    intro w
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) w
  have hnonneg := WSFK.gaussianDensity_nonneg σ t X Z
  unfold RESID311.scalarLiftMass
  change ENNReal.ofReal (Contrib.BHYP.gaussianDensity _ (WSFK.flatRates σ) t
    (WSFK.flatStart X) (WSFK.flatStart Z) * ∫ w,
      Contrib.BHYP.pathWeight (Contrib.RESID311.allowed a L σ)
        (fun _ => sectorGap a.geometry σ) t
        (fun u => Contrib.BHYP.periodicProject (Direction a.q.N) L
          (fun p => Contrib.BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
            (WSFK.flatStart X) (WSFK.flatStart Z) w u p)) ∂independentNoise a.q.N) = _
  simp_rw [constant_weight a L hgeo σ t X Z]
  rw [ENNReal.ofReal_mul hnonneg, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall hn)]
  have hind : (fun w => ENNReal.ofReal ((survival a σ t X Z).indicator
      (fun _ => Real.exp (-t.val * sectorGap a.geometry σ)) w)) =
      (survival a σ t X Z).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ))) := by
    funext w
    by_cases hw : w ∈ survival a σ t X Z <;> simp [hw]
  rw [hind, lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ,
    lift_product a ha L σ t X Y k]
  ac_rfl

end SFLean.Full.W.RESID405

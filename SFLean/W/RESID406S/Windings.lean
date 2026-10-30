module

public import SFLean.W.RESID406S.Product
public import SFLean.W.RESID406S.CoordinateWeights
public import SFLean.W.RESID311.Windings

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID406S
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib
open SFLean.Full.Contrib.SUPT

def liftedWeightedMass (a : CMM.Application) (W : R3 → ℝ) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Start a.q.N) (k : Sector a.q.N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
    ∫⁻ w in productSurvival a σ, ENNReal.ofReal (Real.exp
      (t.val * Thermal.Slab.timePotential W (F2SAN005.assemblePaths a.q.N w)))
      ∂Measure.pi (fun i : Fin a.q.N => euclideanBridge 1
        (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val))
        (fun _ => X i) (liftedEndpoint 1 L (fun _ => Y i) (fun _ => k i)))

theorem mixedFieldKernel_eq_tsum (a : CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    CMM.mixedFieldKernel a W t.val σ X Y =
      ∑' k : Sector a.q.N, liftedWeightedMass a W L σ t X Y k := by
  have (i : Fin a.q.N) : IsFiniteMeasure
      (Measure.sum (fun k : Sector 1 => euclideanBridge 1
        (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val))
        (fun _ => X i) (liftedEndpoint 1 L (fun _ => Y i) k))) := by
    simpa only [Thermal.Slab.freeBridge] using F2SAN005.freeBridge_finite (.torus L) 1
      (kineticCoefficient 3 σ i * t.val) (fun _ => X i) (fun _ => Y i)
  have (i : Fin a.q.N) (k : Sector 1) : IsFiniteMeasure
      (euclideanBridge 1 (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val))
        (fun _ => X i) (liftedEndpoint 1 L (fun _ => Y i) k)) :=
    F2SAN005.euclideanBridge_finite _ _ _ _
  have hS : MeasurableSet (productSurvival a σ) := F2SAN005.measurable_colorSurvival a ha σ
  change ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
    (∫⁻ w in productSurvival a σ, ENNReal.ofReal (Real.exp
      (t.val * Thermal.Slab.timePotential W (F2SAN005.assemblePaths a.q.N w)))
      ∂Measure.pi (fun i => Thermal.Slab.freeBridge a.q.geometry 1
        (kineticCoefficient 3 σ i*t.val) (fun _ => X i) (fun _ => Y i))) = _
  rw [← lintegral_indicator hS]
  simp only [hgeo, Thermal.Slab.freeBridge]
  rw [F2SAN005.pi_sum_finite, lintegral_sum_measure, ← ENNReal.tsum_mul_left,
    ← (F2SAN005.sectorSingleEquiv a.q.N).tsum_eq]
  apply tsum_congr
  intro k
  unfold liftedWeightedMass
  rw [← lintegral_indicator hS]
  rfl

theorem periodicMass_eq_tsum (a : CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : RESID311.Flat a.q.N L) :
    BHYP.periodicMass (Direction a.q.N) L (RESID311.rates σ) (RESID311.allowed a L σ)
      (RESID406.periodicPotential a W L σ) t X Y =
      ∑' k : Sector a.q.N, liftedWeightedMass a W L σ t
        (RESID311.representative a.q.N L X) (RESID311.representative a.q.N L Y) k := by
  unfold BHYP.periodicMass
  rw [← (WSFK.flatSector a.q.N).tsum_eq]
  apply tsum_congr
  intro k
  let x := RESID311.representative a.q.N L X
  let y := liftedEndpoint a.q.N L (RESID311.representative a.q.N L Y) k
  change ENNReal.ofReal (BHYP.gaussianDensity (Direction a.q.N) (WSFK.flatRates σ) t
    (WSFK.flatStart x) (WSFK.flatStart y) * ∫ w,
      BHYP.pathWeight (RESID311.allowed a L σ) (RESID406.periodicPotential a W L σ) t
        (fun u => BHYP.periodicProject (Direction a.q.N) L
          (fun p => BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
            (WSFK.flatStart x) (WSFK.flatStart y) w u p)) ∂independentNoise a.q.N) = _
  simp_rw [periodic_pathWeight a L hgeo W hW σ t x y]
  exact (product_weight a ha W hW σ t x y).symm

end SFLean.Full.W.RESID406S

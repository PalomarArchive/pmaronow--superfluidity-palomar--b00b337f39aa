module

public import SFLean.W.RESID311.Coordinates
public import SFLean.W.CMM08.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID311
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

 def liftedSectorMass (a : Contrib.CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Start a.q.N) (k : Sector a.q.N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t.val * sectorGap a.geometry σ)) *
    (Measure.pi (fun i : Fin a.q.N => euclideanBridge 1
      (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val)) (fun _ => X i)
      (liftedEndpoint 1 L (fun _ => Y i) (fun _ => k i))))
    {w | ∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry (w i u 0)) ∈
      colorAllowed a.geometry σ}

 def scalarLiftMass (a : Contrib.CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Start a.q.N) (k : Sector a.q.N) : ℝ≥0∞ :=
  let x := WSFK.flatStart X
  let y := WSFK.flatStart (liftedEndpoint a.q.N L Y k)
  ENNReal.ofReal (Contrib.BHYP.gaussianDensity (Direction a.q.N)
    (Contrib.RESID311.rates σ) t x y *
    ∫ noise, Contrib.BHYP.pathWeight (Contrib.RESID311.allowed a L σ)
      (fun _ => sectorGap a.geometry σ) t
      (fun u => Contrib.BHYP.periodicProject (Direction a.q.N) L
        (fun p => Contrib.BHYP.bridgePoint (Direction a.q.N)
          (Contrib.RESID311.rates σ) t x y noise u p))
      ∂Contrib.BHYP.bridgeNoiseLaw (Direction a.q.N))

 theorem mass_eq_tsum_scalarLift (a : Contrib.CMM.Application) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Contrib.RESID311.Flat a.q.N L) :
    Contrib.RESID311.mass a L σ t X Y = ∑' k : Sector a.q.N,
      scalarLiftMass a L σ t (Contrib.RESID311.representative a.q.N L X)
        (Contrib.RESID311.representative a.q.N L Y) k := by
  unfold Contrib.RESID311.mass Contrib.BHYP.periodicMass
  rw [← (WSFK.flatSector a.q.N).tsum_eq]
  apply tsum_congr
  intro k
  rfl

 theorem sectorENN_eq_tsum_lifted (a : Contrib.CMM.Application) (ha : a.Valid)
    (L : Length) (hgeo : a.q.geometry = .torus L)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    a.sectorENN t.val σ X Y = ∑' k : Sector a.q.N, liftedSectorMass a L σ t X Y k := by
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
  unfold Fix2.SAND.PathJob.sectorENN
  simp only [hgeo, Thermal.Slab.freeBridge]
  rw [F2SAN005.pi_sum_finite, ← hgeo, Measure.sum_apply _ (F2SAN005.measurable_colorSurvival a ha σ),
    ← ENNReal.tsum_mul_left]
  rw [← (F2SAN005.sectorSingleEquiv a.q.N).tsum_eq]
  apply tsum_congr
  intro k
  rfl

end SFLean.Full.W.RESID311

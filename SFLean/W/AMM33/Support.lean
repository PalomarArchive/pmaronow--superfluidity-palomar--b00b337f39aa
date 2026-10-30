module

public import SFLean.W.AMM33.Heat

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open OAI.HardSphere.GaussianPacking (packingConstant)

theorem freeBridge_starts (g : Geometry) (N : ℕ) (u : ℝ) (X Y : Start N) :
    ∀ᵐ w ∂freeBridge g N u X Y, w zeroTime = X := by
  cases g with
  | container U =>
    exact (Measure.ae_smul_measure
      (OAIBridge.euclidean_endpoint N (duration u) X Y).2 _).mono (fun _ h => h.1)
  | torus L =>
    apply Measure.ae_sum_iff.mpr
    intro k
    exact (Measure.ae_smul_measure
      (OAIBridge.euclidean_endpoint N (duration u) X (liftedEndpoint N L Y k)).2
        (endpointWeight N (duration u) X (liftedEndpoint N L Y k))).mono (fun _ h => h.1)

theorem auxiliaryKernel_zero_of_start (g : Geometry) (A : Finset Site) (n : ℕ)
    (u : ℝ) (y z : R3) (hy : y ∉ neighborhood g A n) :
    auxiliaryKernel g A n u y z = 0 := by
  unfold auxiliaryKernel
  apply measure_mono_null _ (ae_iff.mp (freeBridge_starts g 1 u (fun _ => y) (fun _ => z)))
  intro w hw he
  apply hy
  simpa only [he] using hw zeroTime

theorem auxiliaryKernel_diagonal_bound (L : Length) (A : Finset Site) (n : ℕ)
    (u : ℝ) (hu : 0 < u) (x : R3) :
    auxiliaryKernel (.torus L) A n (3*u) x x ≤
      (neighborhood (.torus L) A n).indicator
        (fun _ => ENNReal.ofReal
          (packingConstant*((L.val^3)⁻¹+u^(-3/2 : ℝ)))) x := by
  by_cases hx : x ∈ neighborhood (.torus L) A n
  · rw [indicator_of_mem hx]
    exact (measure_mono (subset_univ _)).trans (freeBridge_diagonal_bound L u hu x)
  · rw [indicator_of_notMem hx, auxiliaryKernel_zero_of_start _ _ _ _ _ _ hx]

end SFLean.Full.W.AMM33

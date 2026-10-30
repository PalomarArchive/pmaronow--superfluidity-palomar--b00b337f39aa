module

public import SFLean.Full.Contrib.AFD29.Coordinates
public import SFLean.W.DEDUP15.CoordinateExpansion
public import SFLean.W.DEDUP15.GramSeparation
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15

open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def frame (U : E →ₗᵢ[ℂ] Hilbert ℕ) (k : ℕ) : E :=
  U.toContinuousLinearMap.adjoint (coordinateBasis ℕ k)

theorem frame_inner (U : E →ₗᵢ[ℂ] Hilbert ℕ) (k : ℕ) (x : E) :
    inner ℂ (frame U k) x = inner ℂ (coordinateBasis ℕ k) (U x) := by
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem frame_parseval (U : E →ₗᵢ[ℂ] Hilbert ℕ) (x : E) :
    HasSum (fun k => ‖inner ℂ (frame U k) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [frame_inner, U.norm_map] using
    OAI.HardSphere.Density.parseval (coordinateBasis ℕ) (U x)

theorem frame_pair (U : E →ₗᵢ[ℂ] Hilbert ℕ) (x y : E) :
    HasSum (fun k => inner ℂ x (frame U k) * inner ℂ (frame U k) y)
      (inner ℂ x y) := by
  have hc (k : ℕ) : inner ℂ x (frame U k) = inner ℂ (U x) (coordinateBasis ℕ k) := by
    rw [← inner_conj_symm, frame_inner, inner_conj_symm]
  simpa only [hc, frame_inner, U.inner_map_map] using
    (coordinateBasis ℕ).hasSum_inner_mul_inner (U x) (U y)

set_option maxHeartbeats 800000 in
theorem image_coefficient (U : E →ₗᵢ[ℂ] Hilbert ℕ) (T : E →L[ℂ] E) (a b : ℕ) :
    inner ℂ (coordinateBasis ℕ a) (isometricImage U T (coordinateBasis ℕ b)) =
      inner ℂ (frame U a) (T (frame U b)) := by
  simpa only [isometricImage, ContinuousLinearMap.comp_apply, frame] using
    (ContinuousLinearMap.adjoint_inner_left U.toContinuousLinearMap
      (T (frame U b)) (coordinateBasis ℕ a)).symm

end SFLean.Full.W.RESID15

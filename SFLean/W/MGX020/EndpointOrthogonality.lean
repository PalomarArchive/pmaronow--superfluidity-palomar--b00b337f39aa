module

public import SFLean.W.MGX020.EndpointNoise
public import SFLean.W.MGX020.CoordinateTransport

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX020

open SFLean.Full.Defs.Paths SFLean.Full.Area SFLean.Full.Magnetic

theorem N7EndpointOrthogonalityStatement_holds :
    SFLean.Full.Magnetic.N7EndpointOrthogonalityStatement := by
  intro t X n g ht hg
  let f := fun w => (inner ℝ n
    (euclideanArea X (euclideanTrajectory 1 t (fun _ => X) w)) : ℂ) *
      g (euclideanTrajectory 1 t (fun _ => X) w oneTime)
  change Integrable f (coordinateWiener 1) ∧ (∫ w, f w ∂coordinateWiener 1) = 0
  have harea : MemLp (fun w => singleArea 0 (packCoordinates w)) 2
      (coordinateWiener 1) :=
    wiener_convergence.2.1.comp_measurePreserving packCoordinates_preserving
  have hphysical : MemLp (fun w => euclideanArea X
      (euclideanTrajectory 1 t (fun _ => X) w)) 2 (coordinateWiener 1) := by
    simp_rw [physical_area_scaling t ht X]
    exact harea.const_smul (2*t)
  have hf : Integrable f (coordinateWiener 1) :=
    (hphysical.const_inner n).ofReal.integrable_mul hg
  refine ⟨hf, ?_⟩
  let G : SFLean.Full.Defs.Paths.R3 → ℂ :=
    fun y => g (fun _ => X + Real.sqrt (2*t) • y)
  have hgNoise' := hg.comp_measurePreserving coordinateSeries_preserving
  have hendpoint (ξ : Noise3) :
      g (euclideanTrajectory 1 t (fun _ => X) (coordinateSeries ξ) oneTime) =
        G (seriesPath ξ oneTime) := by
    apply congrArg g
    funext i
    rfl
  have hgNoise : MemLp (fun ξ => G (seriesPath ξ oneTime)) 2 noise3Law :=
    MemLp.ae_eq (Filter.Eventually.of_forall hendpoint) hgNoise'
  obtain ⟨_, hzero⟩ := noise_endpoint_orthogonality n G hgNoise
  have hscale (ξ : Noise3) : f (coordinateSeries ξ) =
      (2*t : ℂ) * ((inner ℝ n (singleArea 0 (seriesPath ξ)) : ℂ) *
        G (seriesPath ξ oneTime)) := by
    dsimp only [f]
    rw [physical_area_scaling t ht X, packCoordinates_coordinateSeries,
      inner_smul_right, Complex.ofReal_mul]
    change ((2*t : ℝ) : ℂ) * (inner ℝ n (singleArea 0 (seriesPath ξ)) : ℂ) *
      G (seriesPath ξ oneTime) = _
    push_cast
    ring
  calc
    (∫ w, f w ∂coordinateWiener 1) =
        ∫ ξ, f (coordinateSeries ξ) ∂noise3Law := by
      have hi := integral_map coordinateSeries_preserving.aemeasurable
        (coordinateSeries_preserving.map_eq.symm ▸ hf.aestronglyMeasurable)
      simpa only [coordinateSeries_preserving.map_eq] using hi
    _ = (2*t : ℂ) * (∫ ξ, (inner ℝ n (singleArea 0 (seriesPath ξ)) : ℂ) *
        G (seriesPath ξ oneTime) ∂noise3Law) := by
      simp_rw [hscale]
      exact integral_const_mul _ _
    _ = 0 := by rw [hzero, mul_zero]

end SFLean.Full.W.MGX020

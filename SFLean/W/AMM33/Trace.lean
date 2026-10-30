module

public import SFLean.W.AMM33.Support
public import SFLean.W.AMM33.Geometry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib
open OAI.HardSphere.GaussianPacking (packingConstant packingConstant_pos)

theorem AuxiliaryHeatTraceStatement_holds :
    SFLean.Full.Contrib.AMM.AuxiliaryHeatTraceStatement := by
  refine ⟨packingConstant*volumeConstant,
    mul_pos packingConstant_pos volumeConstant_pos, ?_⟩
  intro q _hq A n u hA _hl hu
  let B : Set (Start 1) := {X | X 0 ∈ neighborhood (SUPT.native q).geometry A n}
  let F : ℝ := packingConstant*(((SUPT.length q).val^3)⁻¹+u^(-3/2 : ℝ))
  have hF : 0 ≤ F := by
    have hL := (SUPT.length q).property
    dsimp [F]
    exact mul_nonneg packingConstant_pos.le (by positivity)
  have hB : MeasurableSet B :=
    (SFLean.Full.W.F2SAN005.neighborhood_open _ _ _).measurableSet.preimage (by fun_prop)
  calc
    AMM.auxiliaryTrace (SUPT.native q) A n u ≤
        ∫⁻ X, B.indicator (fun _ => ENNReal.ofReal F) X
          ∂positionLaw (SUPT.native q).geometry 1 := by
      apply lintegral_mono
      intro X
      exact auxiliaryKernel_diagonal_bound (SUPT.length q) A n u hu (X 0)
    _ = ENNReal.ofReal F * positionLaw (SUPT.native q).geometry 1 B :=
      lintegral_indicator_const hB _
    _ ≤ ENNReal.ofReal F * ENNReal.ofReal (volumeConstant*A.card*((n:ℝ)+1)^3) :=
      mul_le_mul_right (neighborhood_volume_bound (SUPT.length q) A hA n) _
    _ = ENNReal.ofReal
        (packingConstant*volumeConstant*A.card*((n:ℝ)+1)^3*
          (heatCorrection (SUPT.native q).geometry+u^(-3/2 : ℝ))) := by
      rw [← ENNReal.ofReal_mul hF]
      congr 1
      dsimp [F, heatCorrection, physicalVolume, SUPT.native]
      ring

end SFLean.Full.W.AMM33

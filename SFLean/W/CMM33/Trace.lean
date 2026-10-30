module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.CMM33.Heat
public import SFLean.W.CMM33.Geometry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.CMM (auxiliaryTrace)

theorem AuxiliaryHeatTraceStatement_holds :
    SFLean.Full.Contrib.CMM.AuxiliaryHeatTraceStatement := by
  refine ⟨heatConstant*AMM33.volumeConstant,
    mul_pos heatConstant_pos AMM33.volumeConstant_pos, ?_⟩
  intro q _hq A n u hA _hl hu
  let B : Set (Start 1) := {X | X 0 ∈ neighborhood q.geometry A n}
  let F : ℝ := heatConstant*(heatCorrection q.geometry+u^(-3/2 : ℝ))
  have hF : 0 ≤ F := by
    have hhc : 0 ≤ heatCorrection q.geometry := by
      cases q.geometry with
      | torus L => exact inv_nonneg.mpr (pow_nonneg L.property.le 3)
      | container U => exact le_rfl
    exact mul_nonneg heatConstant_pos.le (add_nonneg hhc (by positivity))
  have hB : MeasurableSet B :=
    (SFLean.Full.W.F2SAN005.neighborhood_open _ _ _).measurableSet.preimage (by fun_prop)
  calc
    auxiliaryTrace q A n u ≤
        ∫⁻ X, B.indicator (fun _ => ENNReal.ofReal F) X ∂positionLaw q.geometry 1 := by
      apply lintegral_mono
      intro X
      exact auxiliaryKernel_diagonal_bound q.geometry A n u hu (X 0)
    _ = ENNReal.ofReal F * positionLaw q.geometry 1 B :=
      lintegral_indicator_const hB _
    _ ≤ ENNReal.ofReal F *
        ENNReal.ofReal (AMM33.volumeConstant*A.card*((n:ℝ)+1)^3) :=
      mul_le_mul_right (neighborhood_volume_bound q.geometry A hA n) _
    _ = ENNReal.ofReal
        (heatConstant*AMM33.volumeConstant*A.card*((n:ℝ)+1)^3*
          (heatCorrection q.geometry+u^(-3/2 : ℝ))) := by
      rw [← ENNReal.ofReal_mul hF]
      congr 1
      dsimp [F]
      ring

end SFLean.Full.W.CMM33

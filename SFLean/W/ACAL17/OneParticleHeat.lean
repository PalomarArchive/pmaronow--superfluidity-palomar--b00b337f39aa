module

public import SFLean.W.ACAL17.Killing
public import SFLean.Full.Contrib.ACAL.Energy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL17
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ACAL17

theorem oneParticleHeat_le_bridgeTrace
    (h : OneParticleFiniteBridgeTraceStatement)
    (a : ℝ) (ha : 0 < a) (g : Geometry) (hg : geometryValid g)
    (O : Set Point) (hO : IsOpen O)
    (hfinite : pointLaw g (physicalRegion g ∩ O) ≠ ⊤)
    (t : SFLean.Full.Defs.Paths.Duration) :
    (∑' k, heatWeight t.val⁻¹
      (minmaxOn (formDomain g 0 1 O true) (fun u => a * kinetic u) k)) ≤
      killedDiagonalTrace g O ⟨a * t.val, mul_pos ha t.property⟩ :=
  ENNReal.tsum_le_of_sum_range_le (h a ha g hg O hO hfinite t)

theorem OneParticleHeatStatement_of_finiteBridgeTrace
    (h : OneParticleFiniteBridgeTraceStatement) :
    SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := by
  intro a ha
  refine ⟨4 * max 1 (Real.rpow a (-3 / 2 : ℝ)), ?_, ?_⟩
  · exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · intro _ g hg O hO hfinite t ht
    exact (oneParticleHeat_le_bridgeTrace h a ha g hg O hO hfinite ⟨t, ht⟩).trans
      (killedDiagonalTrace_bound g O hfinite a ha ⟨t, ht⟩)

end SFLean.Full.W.ACAL17

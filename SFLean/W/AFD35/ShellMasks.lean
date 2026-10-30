module

public import SFLean.W.AFD35.Masks
public import SFLean.W.AFD35.Volume

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem ShellMasksStatement_holds : SFLean.Full.Contrib.AFD.ShellMasksStatement := by
  refine ⟨8+6*(maskLip : ℝ)^2, by positivity, ?_⟩
  intro g _ A hA _ h hh
  obtain ⟨hi, ho⟩ := shellMasks_lipschitz g A hA h
  obtain ⟨hpi, hpo⟩ := shellMasks_periodic g A h
  refine ⟨shellRegion g A h, shellMasks g A h, shellRegion_open g A hA h,
    ⟨⟨maskLip, hi, ho⟩, hpi, hpo, shellMasks_partition g A h, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hd := shellMasks_tsupport g A hA h hx
    change distanceTo g A x ≤ h+3/4 at hd
    change distanceTo g A x < h+2
    linarith
  · calc
      _ ≤ 8*(h+4)^3*(A.card : ℝ) := shellRegion_size g A hA h hh
      _ ≤ (8+6*(maskLip : ℝ)^2)*(h+4)^3*(A.card : ℝ) := by
        gcongr
        nlinarith [sq_nonneg (maskLip : ℝ)]
  · intro x hx
    have he := shellAngle_zero g A h x (by linarith)
    simp [shellMasks, he]
  · intro x hx
    have he := shellAngle_half_pi g A h x (by linarith)
    simp [shellMasks, he]
  · exact shellMasks_cost_le g A hA h _ (by linarith)

end SFLean.Full.W.AFD35

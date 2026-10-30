module

public import SFLean.Full.Contrib.AFC.CutoffGlue
public import SFLean.W.AFC.Gaussian
public import SFLean.W.AFC.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.W.AFC

theorem map_irregular_le (s : Spatial) (q : Parameters) (F : SinglePath → SinglePath)
    (hF : Measurable F)
    (h : ∀ w, marginRegular s q w → pathDiameter w ≤ density q^(1/12 : ℝ) →
      regular s q (F w)) :
    ((motion (delta q) 0).map F) {w | ¬regular s q w} ≤
      motion (delta q) 0 {w | motionFailure s q w} := by
  have hE : MeasurableSet {w | ¬regular s q w} := (regular_measurable s q).compl
  rw [Measure.map_apply hF hE]
  apply measure_mono
  intro w hw
  by_cases hm : marginRegular s q w
  · exact Or.inr (lt_of_not_ge fun hd => hw (h w hm hd))
  · exact Or.inl hm

theorem bridgeCutoff_from_pinning (s : Spatial) (hs : spatialRanges s)
    (hm : ∀ j : Fin 3, MarginTestTailStatement s j) (hd : DiameterPaymentStatement)
    (hf : DriftThresholdStatement) (hp : PinRegularStatement) : BridgeCutoffStatement s := by
  intro t a L ht ha hL
  obtain ⟨C, D, hC, hD, hb⟩ := motionFailure_tail s hm hd GaussianMaximumStatement_holds t a ht ha
  obtain ⟨Df, hDf, hsmall⟩ := hf s hs t L ht hL
  refine ⟨C, D+Df, hC, by linarith, ?_⟩
  intro q hqt hqa hDen hq y z hyz
  have hDen' : 2 < density q := by linarith
  have htq : 0 < q.t := by rw [hqt]; exact ht
  have hr : 0 < radius q := radius_pos_of_window s hs q hqa hDen'
  have hsq := hsmall q hqt hqa (by linarith) hq
  rw [← PinMotionLawStatement_holds (delta q) (by dsimp [delta]; positivity) y z]
  exact (map_irregular_le s q (pin y z) (pin_continuous y z).measurable
    (fun w hw hdiam => hp s q L hs hDen' hr htq hL hq hsq y z w hyz hw hdiam)).trans
      (hb q hqt hqa (by linarith) hq)

theorem twoLegCutoff_from_pinning (s : Spatial) (hs : spatialRanges s)
    (hm : ∀ j : Fin 3, MarginTestTailStatement s j) (hd : DiameterPaymentStatement)
    (hf : DriftThresholdStatement) (hp : TwoPinRegularStatement)
    (hh : HalfMotionLawStatement) : TwoLegCutoffStatement s := by
  intro t a L ht ha hL
  obtain ⟨C, D, hC, hD, hb⟩ := motionFailure_tail s hm hd GaussianMaximumStatement_holds t a ht ha
  obtain ⟨Df, hDf, hsmall⟩ := hf s hs t L ht hL
  refine ⟨C, D+Df, hC, by linarith, ?_⟩
  intro q hqt hqa hDen hq y u z v hy hu hz
  have hDen' : 2 < density q := by linarith
  have htq : 0 < q.t := by rw [hqt]; exact ht
  have hr : 0 < radius q := radius_pos_of_window s hs q hqa hDen'
  have hsq := hsmall q hqt hqa (by linarith) hq
  have hlaw : (motion (delta q) 0).map (twoPin y u z) = twoLegs t y u z := by
    simpa only [delta, hqt] using twoPin_motion_law hh t ht y u z
  rw [← hlaw]
  exact (map_irregular_le s q (twoPin y u z) (twoPin_measurable y u z)
    (fun w hw hdiam => hp s q L hs hDen' hr htq hL hq hsq y u z v w
      hy hu hz hw hdiam)).trans (hb q hqt hqa (by linarith) hq)

theorem confinement_from_halfMotion (hh : HalfMotionLawStatement) : ConfinementStatement := by
  obtain ⟨C, c, hC, hc, h⟩ := GaussianMaximumStatement_holds
  refine ⟨C, 9*c/2, hC, by positivity, ?_⟩
  intro t y u z v ht _ht1 hy hu hz
  have hE : MeasurableSet {w : SinglePath | ∃ a : Time, 10 < ‖w a-v‖} := by
    have he : {w : SinglePath | ∃ a : Time, 10 < ‖w a-v‖} =
        ⋃ a : Time, {w | 10 < ‖w a-v‖} := by ext w; simp
    rw [he]
    exact (isOpen_iUnion fun a => isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [← twoPin_motion_law hh t ht y u z,
    Measure.map_apply (twoPin_measurable y u z) hE]
  calc
    _ ≤ motion (2*t) 0 {w | 3 < pathDiameter w} := measure_mono
      (fun w hw => TwoPinEscapeStatement_holds y u z v w hy hu hz hw)
    _ ≤ ENNReal.ofReal (C*Real.exp (-c*3^2/(2*t))) :=
      h (2*t) 3 0 (by positivity) (by norm_num)
    _ = ENNReal.ofReal (C*Real.exp (-(9*c/2)/t)) := by
      congr 3
      ring

end SFLean.Full.Contrib.AFC

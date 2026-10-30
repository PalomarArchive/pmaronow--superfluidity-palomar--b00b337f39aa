module

public import SFLean.W.ARW013.CoarseGrid
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW013
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem gaussianVector_neg (v : NNReal) :
    MeasurePreserving (fun r : R3 => -r)
      ((Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)).map
        (WithLp.toLp 2))
      ((Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)).map
        (WithLp.toLp 2)) := by
  have hs : MeasurePreserving (fun r : ℝ => -r)
      (ProbabilityTheory.gaussianReal 0 v) (ProbabilityTheory.gaussianReal 0 v) :=
    ⟨measurable_neg, by simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)⟩
  have hp : MeasurePreserving (fun r : Fin 3 → ℝ => -r)
      (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v))
      (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)) :=
    measurePreserving_pi _ _ (fun _ : Fin 3 => hs)
  refine ⟨measurable_neg, ?_⟩
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)).map
    ((WithLp.toLp 2) ∘ (fun r => -r)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map (WithLp.toLp 2)) hp.map_eq

theorem midpointNoise_neg (t : Duration) (m : ℕ) :
    MeasurePreserving (fun r : Fin (2^m) → R3 => -r)
      (midpointNoiseLaw t m) (midpointNoiseLaw t m) := by
  let v := Real.toNNReal (t.val / (2 * (2 : ℝ)^m))
  let ν : Measure R3 :=
    (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 v)).map (WithLp.toLp 2)
  exact measurePreserving_pi (fun _ : Fin (2^m) => ν) (fun _ : Fin (2^m) => ν)
    (fun _ => gaussianVector_neg v)

theorem midpoint_integral_odd (t : Duration) (m : ℕ)
    (f : (Fin (2^m) → R3) → ℝ) (hf : Integrable f (midpointNoiseLaw t m))
    (hodd : ∀ r, f (-r) = -f r) :
    (∫ r, f r ∂midpointNoiseLaw t m) = 0 := by
  have hfm : AEStronglyMeasurable f
      ((midpointNoiseLaw t m).map (fun r => -r)) := by
    rw [(midpointNoise_neg t m).map_eq]
    exact hf.aestronglyMeasurable
  have heq := integral_map (midpointNoise_neg t m).aemeasurable
    hfm
  rw [(midpointNoise_neg t m).map_eq] at heq
  simp only [hodd, integral_neg] at heq
  linarith

theorem midpoint_detail_mean (t : Duration) (m : ℕ) (v : Fin (2^m+1) → R3)
    (c : ℝ) (j : Fin 3)
    (hf : Integrable (fun r => c * detailIncrement m v r j) (midpointNoiseLaw t m)) :
    (∫ r, c * detailIncrement m v r j ∂midpointNoiseLaw t m) = 0 := by
  refine midpoint_integral_odd t m (fun r => c * detailIncrement m v r j) hf ?_
  intro r
  simp only [detailIncrement_neg, PiLp.neg_apply, mul_neg]

end SFLean.Full.W.ARW013

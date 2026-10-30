module

public import SFLean.Full.Release.WindingV2.Solution
public import SFLean.W.PATH035.Tightness

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Submission
open SFLean.Full.Challenge.V2.Winding

/-- The rescaled winding laws are tight along every density-convergent admissible
sequence. The uniform second moment from Corollary 1.4 controls their tails. -/
theorem winding_tightness :
    ∀ (a ρ : ℝ) (β : Paths.Duration), 0 < a → 0 < ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → Paths.Length),
    (∀ k, 0 < N k) → (∀ k, (Paths.allowed (N k) (L k) a).Nonempty) →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    IsTightMeasureSet (Set.range (fun k => (Paths.bose (N k) (L k) a β).map
      (scaledWinding (N k) (L k) β ρ))) := by
  intro a ρ β ha hρ N L hN hA hconv
  obtain ⟨C, hC, hbound⟩ :=
    SFLean.Full.Release.WindingV2.Solution.corollary_1_4_moments
      a ρ β ha hρ N L hN hA hconv 2 (by norm_num)
  let ν : ℕ → Measure Paths.R3 := fun k =>
    (Paths.bose (N k) (L k) a β).map (scaledWinding (N k) (L k) β ρ)
  have hreg (k : ℕ) := SFLean.Full.Release.WindingV2.Solution.law_regularity
    (N k) (L k) a β (hN k) ha (hA k)
  have hscaled (k : ℕ) : Measurable (scaledWinding (N k) (L k) β ρ) := by
    unfold scaledWinding
    exact (measurable_const : Measurable (fun _ : Paths.Sample (N k) (L k) =>
      ((Real.sqrt (β.val * ρ * (L k).val))⁻¹ : ℝ))).smul (hreg k).2.2.2.1
  refine SFLean.Full.W.PATH035.TightnessFromMomentsStatement_holds ν ?_ C hC ?_
  · intro k
    let := (hreg k).2.2.1
    change IsProbabilityMeasure ((Paths.bose (N k) (L k) a β).map
      (scaledWinding (N k) (L k) β ρ))
    infer_instance
  · intro k
    change (∫⁻ x : Paths.R3, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂ν k) ≤ ENNReal.ofReal C
    rw [show ν k = (Paths.bose (N k) (L k) a β).map
      (scaledWinding (N k) (L k) β ρ) from rfl]
    rw [lintegral_map (by fun_prop) (hscaled k)]
    calc
      _ = ENNReal.ofReal (∫ s, ‖scaledWinding (N k) (L k) β ρ s‖ ^ (2 : ℝ)
          ∂Paths.bose (N k) (L k) a β) := by
        simpa only [Real.rpow_eq_pow, Real.rpow_two] using
          (ofReal_integral_eq_lintegral_ofReal (hbound k).1
            (Filter.Eventually.of_forall (fun s =>
              Real.rpow_nonneg (norm_nonneg _) _))).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hbound k).2

end SFLean.Submission

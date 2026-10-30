module

public import SFLean.Full.Routes.Splits

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.RTW088

open SFLean.Full.Routes

theorem orderedMoment_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (X : ℕ → Ω → ℝ) :
    orderedMoment μ n 1 X = ∫ ω, ∑ u ∈ Finset.range (n + 1), X u ω ∂μ := by
  simp [orderedMoment, Finset.powersetCard_one]

theorem OrderedFirstMeanDerivationStatement_holds :
    SFLean.Full.Routes.OrderedFirstMeanDerivationStatement := by
  intro hstep Ω _ μ n F X B hbounds
  obtain ⟨hint, hrec⟩ := hstep Ω μ n F X B hbounds
  refine ⟨hint, ?_⟩
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp [orderedMoment_one]
  | succ r hr ih =>
    calc
      orderedMoment μ n (r + 1) X ≤ B * orderedMoment μ n r X := hrec r hr
      _ ≤ B * (B ^ (r - 1) * (∫ ω, ∑ u ∈ Finset.range (n + 1), X u ω ∂μ)) :=
        mul_le_mul_of_nonneg_left ih hbounds.2.1
      _ = B ^ ((r + 1) - 1) * (∫ ω, ∑ u ∈ Finset.range (n + 1), X u ω ∂μ) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr, Nat.add_sub_cancel]

end SFLean.Full.W.RTW088

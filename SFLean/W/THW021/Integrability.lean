module

public import SFLean.Full.Thermal.Energy.Foundations
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW021

open SFLean.Full.Thermal.Energy

lemma particleSum_measurable (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    Measurable (particleSum (j := j) W) :=
  Finset.measurable_sum _ (fun i _ => hW.1.comp (measurable_pi_apply i))

lemma particleSum_norm_bound (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    ∃ C : ℝ, ∀ X : Config j, ‖particleSum W X‖ ≤ C := by
  obtain ⟨_, M, _, hW⟩ := hW
  refine ⟨j * M, fun X => ?_⟩
  unfold particleSum
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun i _ => (hW (X i)).1))]
  calc
    ∑ i, W (X i) ≤ ∑ _i : Fin j, M :=
      Finset.sum_le_sum (fun i _ => (hW (X i)).2)
    _ = j * M := by simp

theorem PotentialIntegrabilityStatement_holds : PotentialIntegrabilityStatement := by
  intro g j W hW u
  obtain ⟨C, hC⟩ := particleSum_norm_bound j W hW
  exact (Lp.memLp u.1).norm.integrable_sq.bdd_mul
    (particleSum_measurable j W hW).aestronglyMeasurable (Eventually.of_forall hC)

theorem FieldPairIntegrabilityStatement_holds : FieldPairIntegrabilityStatement := by
  intro g j W hW u v
  obtain ⟨C, hC⟩ := particleSum_norm_bound j W hW
  have hi := ((Lp.memLp v.1).star.integrable_mul (Lp.memLp u.1)).bdd_mul
    (Complex.measurable_ofReal.comp (particleSum_measurable j W hW)).aestronglyMeasurable
    (Eventually.of_forall (fun X => by simpa using hC X))
  simpa only [Pi.mul_apply, Pi.star_apply, Function.comp_apply, mul_assoc] using hi

end SFLean.Full.W.THW021

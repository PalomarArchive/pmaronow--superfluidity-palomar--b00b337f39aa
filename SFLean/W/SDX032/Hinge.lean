module

public import SFLean.Full.Thermal.Sandwich.Majorization
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX032

open SFLean.Full.Thermal.Sandwich

/-- The supremum of finite shifted sums equals the sum of positive parts. -/
theorem HingeVariationalStatement_holds {I : Type*} :
    SFLean.Full.Thermal.Sandwich.HingeVariationalStatement I := by
  classical
  intro u h
  have hnonneg (i : I) : 0 ≤ hinge (u i) h := le_max_right _ _
  unfold hingeSum
  rw [ENNReal.tsum_eq_iSup_sum]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    let t := s.filter (fun i => 0 ≤ u i - h)
    have hs : (∑ i ∈ s, hinge (u i) h) = ∑ i ∈ t, (u i - h) := by
      dsimp [t]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      unfold hinge
      split_ifs with hi
      · exact max_eq_left hi
      · exact max_eq_right (le_of_not_ge hi)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i), hs]
    exact le_iSup_of_le t le_rfl
  · refine iSup_le fun s => ?_
    calc
      ENNReal.ofReal (∑ i ∈ s, (u i - h)) ≤
          ENNReal.ofReal (∑ i ∈ s, hinge (u i) h) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => le_max_left _ _)
      _ = ∑ i ∈ s, ENNReal.ofReal (hinge (u i) h) :=
        ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)
      _ ≤ ⨆ t : Finset I, ∑ i ∈ t, ENNReal.ofReal (hinge (u i) h) :=
        le_iSup_of_le s le_rfl

/-- The scalar hinge integral and countable Tonelli give the exponential sum. -/
theorem HingeTonelliStatement_holds {I : Type*} [Countable I] :
    SFLean.Full.Thermal.Sandwich.HingeTonelliStatement I := by
  intro hexp u q hq
  have hc (i : I) : Continuous
      (fun h : ℝ => q ^ 2 * Real.exp (q * h) * hinge (u i) h) := by
    unfold hinge
    fun_prop
  calc
    (∑' i, ENNReal.ofReal (Real.exp (q * u i))) =
        ∑' i, ∫⁻ h, ENNReal.ofReal
          (q ^ 2 * Real.exp (q * h) * hinge (u i) h) ∂realLaw :=
      tsum_congr (fun i => (hexp q (u i) hq).symm)
    _ = ∫⁻ h, ∑' i, ENNReal.ofReal
          (q ^ 2 * Real.exp (q * h) * hinge (u i) h) ∂realLaw :=
      (lintegral_tsum (fun i => (hc i).measurable.ennreal_ofReal.aemeasurable)).symm
    _ = ∫⁻ h, ENNReal.ofReal (q ^ 2 * Real.exp (q * h)) * hingeSum u h ∂realLaw := by
      apply lintegral_congr
      intro h
      simp only [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg q) (Real.exp_nonneg _)),
        ENNReal.tsum_mul_left, hingeSum]

end SFLean.Full.W.SDX032

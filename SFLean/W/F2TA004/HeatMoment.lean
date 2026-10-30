module

public import SFLean.Full.Fix2.THM1.Spectral
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section

namespace SFLean.Full.W.F2TA004

open SFLean.Full.Thermal.Energy SFLean.Full.Fix2.THM1
open scoped ENNReal

/-- Two positive temperatures control an absolute first heat moment. -/
theorem heatMoment_bound (T e : ℝ) (hT : 0 < T) :
    Real.exp (-e / T) * |e| ≤
      (2 * T) * (Real.exp (-e / (2 * T)) + Real.exp (-e / (T / 2))) := by
  have h2T : 0 < 2 * T := by positivity
  have haux : |e| / (2 * T) ≤ Real.exp (|e| / (2 * T)) := by
    linarith [Real.add_one_le_exp (|e| / (2 * T))]
  have habs := (div_le_iff₀ h2T).mp haux
  calc
    Real.exp (-e / T) * |e| ≤
        Real.exp (-e / T) * (Real.exp (|e| / (2 * T)) * (2 * T)) :=
      mul_le_mul_of_nonneg_left habs (Real.exp_nonneg _)
    _ = (2 * T) * Real.exp (-e / T + |e| / (2 * T)) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ h2T.le
      by_cases he : 0 ≤ e
      · rw [abs_of_nonneg he]
        have heq : -e / T + e / (2 * T) = -e / (2 * T) := by field_simp; ring
        rw [heq]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_neg (lt_of_not_ge he)]
        have harg : -e / T + -e / (2 * T) ≤ -e / (T / 2) := by
          field_simp
          nlinarith
        exact (Real.exp_le_exp.mpr harg).trans
          (le_add_of_nonneg_left (Real.exp_nonneg _))

/-- Heat comparison and the finite minmax spectrum supply the absolute moment. -/
theorem weightedMinmaxHeat_from_heatComparison
    (p : Parameters) (d : ThermalData p.geometry)
    (hg : geometryValid p.geometry) (hT : 0 < p.T)
    (hd : MinmaxBasisStatement p d) (hh : HeatComparisonStatementV2) :
    WeightedMinmaxHeatStatementV2 p := by
  intro j hj hn W hW
  have hfin := (hd j hj hn W hW).1
  obtain ⟨C, _, hc⟩ := hh
  obtain ⟨M, hM, hWM⟩ := hW.2
  have hweight (t : ℝ) (k : ℕ) :
      heatWeight t (spectralLevel p.geometry (radius p) j W k) =
        ENNReal.ofReal (Real.exp (-(spectralLevel p.geometry (radius p) j W k).toReal / t)) := by
    simp only [heatWeight, ite_eq_right (hfin k).2, ite_eq_right (hfin k).1]
  have hexp (t : ℝ) (ht : 0 < t) : Summable (fun k =>
      Real.exp (-(spectralLevel p.geometry (radius p) j W k).toReal / t)) := by
    let pt : Parameters := { p with T := t }
    have hbound := hc pt hg ht j W M hW (fun x => (hWM x).2) hM
    have hfinite : partition pt j W ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
    have hs : (∑' k, heatWeight t
        (spectralLevel p.geometry (radius p) j W k)) ≠ ⊤ := by
      simpa only [partition, ite_eq_right (Nat.ne_of_gt hj), pt, radius, density] using hfinite
    simp only [hweight] at hs
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.summable_toReal hs
  have hsum := ((hexp (2 * p.T) (by positivity)).add
    (hexp (p.T / 2) (by positivity))).mul_left (2 * p.T)
  have hmoment := hsum.of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_nonneg _) (abs_nonneg
      (spectralLevel p.geometry (radius p) j W k).toReal))
    (fun k => heatMoment_bound p.T
      (spectralLevel p.geometry (radius p) j W k).toReal hT)
  simpa only [hweight, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hmoment

end SFLean.Full.W.F2TA004

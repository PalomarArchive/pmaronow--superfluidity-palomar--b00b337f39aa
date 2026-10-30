module

public import SFLean.W.AMM13.Mesh

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

theorem half_bad_tail (hhalf : MotionHalfProductStatement) (s : Spatial)
    (hfree : FreeMotionCutoffStatement s) (t : ℝ) (ht : 0 < t) :
    ∃ C D : ℝ, 0 < C ∧ 2 < D ∧ ∀ q : Parameters,
      q.t = t → alphaWindow s q → D ≤ density q → scaleRanges s q →
      ∀ y, motion t y (halfBad s q) ≤ ENNReal.ofReal (C*density q^(-12 : ℝ)) := by
  obtain ⟨C, D, hC, hD, htail⟩ := hfree t 24 ht (by norm_num)
  refine ⟨Real.sqrt C, D, Real.sqrt_pos.mpr hC, hD, ?_⟩
  intro q hqt ha hd hs y
  have hdpos : 0 < density q := lt_trans (by norm_num) (hD.trans_le hd)
  have hqpos : 0 < q.t := by simpa only [hqt] using ht
  have hp : (motion t y (halfBad s q))^2 ≤ ENNReal.ofReal (C*density q^(-24 : ℝ)) := by
    rw [← hhalf t y _ ht (halfBad_measurable s q) (halfBad_translation s q)]
    have hsub : {w : SinglePath | left w ∈ halfBad s q ∧ right w ∈ halfBad s q} ⊆
        {w | ¬regular s q w} := fun w hw =>
      two_bad_halves_irregular s q w hqpos hdpos hs.1 hw
    apply (measure_mono hsub).trans
    simpa only [delta, hqt] using htail q hqt ha hd hs y
  have he : (Real.sqrt C*density q^(-12 : ℝ))^2 = C*density q^(-24 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_mul_natCast hdpos.le]
    norm_num
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2:ℕ) ≠ 0)).mp
  rw [← ENNReal.ofReal_pow (by positivity), he]
  exact hp

theorem half_bad_budgets (hhalf : MotionHalfProductStatement) (s : Spatial)
    (hfree : FreeMotionCutoffStatement s) :
    ∃ Cr D0 : ℝ → ℝ, (∀ t, 0 < Cr t) ∧ (∀ t, 2 < D0 t) ∧
      ∀ t, 0 < t → ∀ q : Parameters, q.t = t → alphaWindow s q →
        D0 t ≤ density q → scaleRanges s q →
        ∀ y, motion t y (halfBad s q) ≤ ENNReal.ofReal (Cr t*density q^(-12 : ℝ)) := by
  classical
  have hall : ∀ t : ℝ, ∃ C D : ℝ, 0 < C ∧ 2 < D ∧
      (0 < t → ∀ q : Parameters, q.t = t → alphaWindow s q →
        D ≤ density q → scaleRanges s q →
        ∀ y, motion t y (halfBad s q) ≤ ENNReal.ofReal (C*density q^(-12 : ℝ))) := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨C, D, hC, hD, h⟩ := half_bad_tail hhalf s hfree t ht
      exact ⟨C, D, hC, hD, fun _ => h⟩
    · exact ⟨1, 3, by norm_num, by norm_num, fun h => (ht h).elim⟩
  choose Cr D0 hCr hD0 htail using hall
  exact ⟨Cr, D0, hCr, hD0, htail⟩

end SFLean.Full.W.AMM13

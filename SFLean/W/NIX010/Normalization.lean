module

public import SFLean.Full.Normal.ActualNormalizationSlice

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.NIX010
open SFLean.Full.Operators SFLean.Full.Normal

theorem cutoff_bounds {a r : ℝ} (ha : 0 < a) :
    0 ≤ cutoff a r ∧ cutoff a r ≤ 1 := by
  exact ⟨le_min (by norm_num) (div_nonneg (le_max_left _ _) ha.le), min_le_left _ _⟩

theorem nearestCutoff_bounds (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a)
    (X : Configuration n L) (y : Torus L) :
    0 ≤ nearestCutoff n L a X y ∧ nearestCutoff n L a X y ≤ 1 := by
  classical
  by_cases hn : n = 0
  · simp [nearestCutoff, hn]
  · rw [nearestCutoff, ite_eq_right hn]
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hb : BddBelow (Set.range (fun j => cutoff a (torusDistance L y (X j)))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (cutoff_bounds ha).1
    constructor
    · apply le_csInf ⟨_, mem_range_self i⟩
      rintro _ ⟨j, rfl⟩
      exact (cutoff_bounds ha).1
    · exact (csInf_le hb (mem_range_self i)).trans (cutoff_bounds ha).2

theorem rawOrbital_bounds (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a)
    (X : Configuration n L) (y : Torus L) :
    0 ≤ rawOrbital n L a X y ∧ rawOrbital n L a X y ^ 2 ≤ 1 / L.val ^ 3 := by
  have hc := nearestCutoff_bounds n L a ha X y
  have hv : 0 < L.val ^ 3 := pow_pos L.property _
  constructor
  · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hc.1
  · rw [rawOrbital, mul_pow, inv_pow, Real.sq_sqrt hv.le, one_div]
    apply mul_le_of_le_one_right (inv_nonneg.mpr hv.le)
    nlinarith [hc.1, hc.2]

theorem OrbitalNormalizationAssemblyStatement_holds :
    SFLean.Full.Normal.OrbitalNormalizationAssemblyStatement := by
  intro hmass n L a ha he X
  obtain ⟨hi, hu⟩ := orbital_unit hmass n L a ha he X
  have hlo := (hmass n L a ha he X).2.1
  have hm : 0 < orbitalMass n L a X := (sub_pos.mpr he).trans_le hlo
  have hv : 0 < L.val ^ 3 := pow_pos L.property _
  refine ⟨hi, hu, fun y => ?_⟩
  have hb := rawOrbital_bounds n L a ha X y
  refine ⟨div_nonneg hb.1 (Real.sqrt_nonneg _), ?_⟩
  rw [orbital, div_pow, Real.sq_sqrt hm.le]
  calc
    rawOrbital n L a X y ^ 2 / orbitalMass n L a X ≤
        (1 / L.val ^ 3) / orbitalMass n L a X :=
      div_le_div_of_nonneg_right hb.2 hm.le
    _ ≤ (1 / L.val ^ 3) / (1 - exclusion n L a) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr he) hlo
    _ = 1 / (L.val ^ 3 * (1 - exclusion n L a)) := by rw [div_div]

end SFLean.Full.W.NIX010

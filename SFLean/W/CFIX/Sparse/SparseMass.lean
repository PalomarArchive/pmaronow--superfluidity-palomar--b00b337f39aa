module

public import SFLean.W.CFIX.Sparse.Core
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL

theorem SparseMassStatement_holds : SFLean.Full.Contrib.CCAL.SparseMassStatement := by
  intro hP p U hg hp ha u hu hn
  rcases p with ⟨g, N, alpha, T⟩
  dsimp only at hg
  subst g
  dsimp only at ha hp hu hn ⊢
  let l := Real.rpow alpha (-(1/2) : ℝ)
  have hα : 0 < alpha := lt_of_lt_of_le zero_lt_one ha
  have hl : 0 < l := Real.rpow_pos_of_pos hα _
  have hU : MeasurableSet U := hp.1.1.1.measurableSet
  have hb := denseExpect_bounds U l u
  refine ⟨denseCount_integrable U l u, hb.1, ?_, ?_⟩
  · change vectorExpect u (fun X => (denseCount U l X : ℝ)) ≤ (N : ℝ)
    simpa only [hn, one_pow, mul_one] using hb.2
  · have hs := sparse_form_bound hP U hU _ l hl u hu
    rw [hn, one_pow, mul_one] at hs
    have hl2 : l^2 = alpha⁻¹ := by
      dsimp only [l]
      have h := Real.rpow_mul_natCast hα.le (-(1/2) : ℝ) 2
      norm_num at h
      simpa only [Real.rpow_eq_pow, Real.rpow_neg_one] using h.symm
    have hscale : alpha*(3*l^2/Real.pi^2) = 3/Real.pi^2 := by
      rw [hl2]
      field_simp [hα.ne']
    have hpi : 3/Real.pi^2 ≤ (1 : ℝ) := by
      apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
      nlinarith [Real.pi_gt_three]
    change alpha*((N : ℝ)-vectorExpect u (fun X => (denseCount U l X : ℝ))) ≤ kinetic u
    calc
      _ ≤ alpha*((3*l^2/Real.pi^2)*kinetic u) :=
        mul_le_mul_of_nonneg_left hs hα.le
      _ = (3/Real.pi^2)*kinetic u := by rw [← mul_assoc, hscale]
      _ ≤ kinetic u := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi (kinetic_nonneg u)

end SFLean.Full.W.CFIX

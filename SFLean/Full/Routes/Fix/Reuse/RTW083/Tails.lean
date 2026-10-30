module

-- Reused proof work from RTW083.
public import SFLean.Full.Routes.Fix.Reuse.RTW083.Components
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Classical Topology

namespace SFLean.Full.Routes.Fix.Reuse.RTW083

open SFLean.Full.Routes

theorem infiniteComponentNull_of_animalTail (htail : AnimalTailStatement) :
    InfiniteComponentNullStatement := by
  intro K r x ν p hK hr hν hp hq hrare
  let q : ℝ := (2*r+1:ℕ)^6 * p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : ENNReal.ofReal q < 1 := by
    simpa only [← ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq
  apply le_antisymm _ zero_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [← ENNReal.ofReal_pow hq0]
  apply le_trans _ (htail K r m x ν p hK hr hm hν hp hrare)
  apply measure_mono
  intro B hB
  obtain ⟨F, hFC, hfin, hcard⟩ := hB.2.exists_subset_ncard_eq m
  refine ⟨hB.1, hfin.toFinset, ?_, ?_⟩
  · simpa only [hfin.coe_toFinset] using hFC
  · rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]

theorem summable_moment_series (p : ℝ) (hp : 0 ≤ p) (hsmall : p ≤ 1/1458) (k : ℕ) :
    Summable (fun m : ℕ => (m+1:ℝ)^k * (729*p)^(m+1)) := by
  have hq : ‖729*p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one k hq
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs

theorem square_eq_tsum (n : ℕ) :
    ENNReal.ofReal ((n : ℝ)^2) = ∑' m : ℕ,
      if n = m+1 then ENNReal.ofReal ((m+1:ℝ)^2) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · have he : n-1+1 = n := by omega
    rw [tsum_eq_single (n-1)]
    · rw [ite_eq_left he.symm]
      have hc : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast he
      rw [hc]
    · intro m hm
      have hne : n ≠ m+1 := by omega
      exact ite_eq_right hne

theorem componentSecondMoment_of_animalTail (htail : AnimalTailStatement) :
    ComponentSecondMomentStatement := by
  intro K x ν p hK hν hp hsmall hrare
  let size := fun B : Cell K → Bool => (component 1 {z | B z = true} x).ncard
  have hmeas := measurable_component_ncard 1 x
  have he : (fun B => ENNReal.ofReal ((size B : ℝ)^2)) =
      fun B => ∑' m : ℕ,
        if size B = m+1 then ENNReal.ofReal ((m+1:ℝ)^2) else 0 := by
    funext B
    exact square_eq_tsum (size B)
  change (∫⁻ B, ENNReal.ofReal ((size B : ℝ)^2) ∂ν) ≤ _
  rw [he, lintegral_tsum]
  · calc
      _ = ∑' m : ℕ, ENNReal.ofReal ((m+1:ℝ)^2) * ν {B | size B = m+1} := by
        apply tsum_congr
        intro m
        simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
          (lintegral_indicator_const (μ := ν) (s := {B | size B = m+1})
            (measurableSet_eq_fun hmeas measurable_const) (ENNReal.ofReal ((m+1:ℝ)^2)))
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((m+1:ℝ)^2) * ENNReal.ofReal ((729*p)^(m+1)) := by
        apply ENNReal.tsum_le_tsum
        intro m
        apply mul_le_mul' le_rfl
        apply le_trans _ (by
          simpa only [show ((2*1+1:ℕ)^6 : ℝ) = 729 by norm_num] using
            htail K 1 (m+1) x ν p hK (by norm_num) (by omega) hν hp hrare)
        apply measure_mono
        intro B hB
        have hpos : 0 < size B := by change size B = m+1 at hB; omega
        have hfin := Set.finite_of_ncard_pos hpos
        have hx : B x = true := by
          by_contra hnot
          have hz := component_empty_of_not_mem 1 {z | B z = true} x hnot
          have he0 : size B = 0 := by simp [size, hz]
          omega
        refine ⟨hx, hfin.toFinset, ?_, ?_⟩
        · exact hfin.coe_toFinset.le
        · rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact le_of_eq hB.symm
      _ = ENNReal.ofReal (∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
          (summable_moment_series p hp hsmall 2)]
        apply tsum_congr
        intro m
        exact (ENNReal.ofReal_mul (by positivity)).symm
  · intro m
    exact (measurable_const.ite (measurableSet_eq_fun hmeas measurable_const)
      measurable_const).aemeasurable

end SFLean.Full.Routes.Fix.Reuse.RTW083

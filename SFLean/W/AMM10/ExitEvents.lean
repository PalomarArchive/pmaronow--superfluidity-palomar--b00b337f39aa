module

public import SFLean.W.AMM10.Prefix
public import SFLean.W.F2SAN005.ExitMeasurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (Time R3)
open SFLean.Full.Thermal.Slab

theorem exitTime_le_half_of_count (z : SinglePath) (k : ℕ)
    (hk : k ≤ halfExitCount z) : exitTime z k ≤ 1/2 := by
  by_cases hzero : k = 0
  · subst k
    simp [exitTime]
  have hlt : k < sInf {n : ℕ | (1/2 : ℝ) < exitTime z n} := by
    change k ≤ sInf {n : ℕ | (1/2 : ℝ) < exitTime z n} - 1 at hk
    omega
  exact le_of_not_gt (Nat.notMem_of_lt_sInf hlt)

theorem early_exit_subset (a : ℝ) (ha : 0 < a) (ha2 : a ≤ 1/2) :
    {z : SinglePath | exitTime z 1 ≤ a} ⊆
      prefixPath ⟨a, ha.le, by linarith⟩ ⁻¹' {z | (1/2 : ℝ) < pathDiameter z} := by
  intro z hz
  have heq : exitTime z 1 = F2SAN005.exitStep (z, (0 : Time)) := by
    simp [exitTime, F2SAN005.exitStep, F2SAN005.exitStepSet, clampTime]
  obtain ⟨b, _, hba, hb⟩ :=
    (F2SAN005.exitStep_le_iff (z, (0 : Time)) a (by linarith)).mp (heq ▸ hz)
  let v : Time := ⟨a, ha.le, by linarith⟩
  let s : Time := ⟨b.val/a, div_nonneg b.property.1 ha.le, (div_le_one ha).mpr hba⟩
  have htime : OAI.HardSphere.Wiener.prefixTime v s = clampTime b.val := by
    apply Subtype.ext
    change a * (b.val / a) = min 1 (max 0 b.val)
    rw [mul_div_cancel₀ _ ha.ne', max_eq_right b.property.1,
      min_eq_right (by linarith [b.property.2] : b.val ≤ 1)]
  have hzero : OAI.HardSphere.Wiener.prefixTime v (0 : Time) = (0 : Time) := by
    apply Subtype.ext
    change a * 0 = 0
    ring
  have hd := AFC.norm_sub_le_diameter (prefixPath v z) s 0
  change (1/2 : ℝ) < pathDiameter (prefixPath v z)
  have hh : 1 ≤ ‖prefixPath v z s - prefixPath v z 0‖ := by
    simpa only [prefixPath, ContinuousMap.coe_mk, htime, hzero] using hb
  linarith

theorem first_exit_small_time (hmax : GaussianMaximumStatement) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ u r y,
      0 < u → 0 < r → r ≤ u/2 →
      motion u y {z | u*exitTime z 1 ≤ r} ≤
        ENNReal.ofReal (C*Real.exp (-d/r)) := by
  obtain ⟨C, c, hC, hc, hgauss⟩ := hmax
  refine ⟨C, c/4, hC, by positivity, ?_⟩
  intro u r y hu hr hru
  let a : Time := ⟨r/u, (div_pos hr hu).le, by
    have h := (div_le_iff₀ hu).mpr (by linarith : r ≤ 1*u)
    simpa using h⟩
  have ha : a.val ≤ 1/2 := (div_le_iff₀ hu).mpr (by linarith)
  have hsub : {z : SinglePath | u*exitTime z 1 ≤ r} ⊆
      prefixPath a ⁻¹' {z | (1/2 : ℝ) < pathDiameter z} := by
    intro z hz
    apply early_exit_subset a.val (div_pos hr hu) ha
    exact (le_div_iff₀ hu).mpr (by simpa [mul_comm] using hz)
  calc
    _ ≤ motion u y (prefixPath a ⁻¹' {z | (1/2 : ℝ) < pathDiameter z}) :=
      measure_mono hsub
    _ = ((motion u y).map (prefixPath a)) {z | (1/2 : ℝ) < pathDiameter z} := by
      rw [Measure.map_apply (prefixPath_continuous a).measurable
        (measurableSet_lt measurable_const AFC.pathDiameter_continuous.measurable)]
    _ = motion r y {z | (1/2 : ℝ) < pathDiameter z} := by
      rw [motion_prefix u hu.le y a]
      have ht : u*a.val = r := by
        dsimp [a]
        exact mul_div_cancel₀ _ hu.ne'
      rw [ht]
    _ ≤ ENNReal.ofReal (C*Real.exp (-c*(1/2 : ℝ)^2/r)) :=
      hgauss r (1/2) y hr (by norm_num)
    _ = _ := by congr 3 <;> ring

theorem first_exit_cutoff_tail (hmax : GaussianMaximumStatement) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ u r y, 0 < u → 0 < r →
      motion u y {z | exitTime z 1 ≤ 1/2 ∧ u*exitTime z 1 ≤ r} ≤
        ENNReal.ofReal (C*Real.exp (-d/r)) := by
  obtain ⟨C, d, hC, hd, hsmall⟩ := first_exit_small_time hmax
  refine ⟨C, d, hC, hd, ?_⟩
  intro u r y hu hr
  by_cases hru : r ≤ u/2
  · exact (measure_mono (fun _ h => h.2)).trans (hsmall u r y hu hr hru)
  · have hhalf : 0 < u/2 := by positivity
    calc
      _ ≤ motion u y {z | u*exitTime z 1 ≤ u/2} := by
        apply measure_mono
        intro z hz
        exact (mul_le_mul_of_nonneg_left hz.1 hu.le).trans_eq (by ring)
      _ ≤ ENNReal.ofReal (C*Real.exp (-d/(u/2))) :=
        hsmall u (u/2) y hu hhalf le_rfl
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.exp_le_exp.mpr
        have hdiv : d/r ≤ d/(u/2) :=
          div_le_div_of_nonneg_left hd.le hhalf (le_of_not_ge hru)
        simpa only [neg_div] using neg_le_neg hdiv

end SFLean.Full.W.AMM10

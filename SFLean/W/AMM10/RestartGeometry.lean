module

public import SFLean.W.AMM10.ExitEvents
public import SFLean.Full.Contrib.AMM10.Iteration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10

theorem exitTime_monotone (z : SinglePath) : Monotone (exitTime z) := by
  apply monotone_nat_of_le_succ
  intro n
  apply le_csInf (show ({a : ℝ | exitTime z n ≤ a ∧ a ≤ 1/2 ∧
    1 ≤ ‖z (clampTime a)-z (clampTime (exitTime z n))‖} ∪ {1}).Nonempty from ⟨1, Or.inr rfl⟩)
  intro a ha
  rcases ha with ha | ha
  · exact ha.1
  · simpa only [Set.mem_singleton_iff.mp ha] using (F2SAN005.exitTime_mem_time z n).2

theorem relative_time_mem (a : SFLean.Full.Defs.Paths.Time) {r : ℝ}
    (ha : a.val ≤ 1/2) (har : a.val ≤ r) (hr : r ≤ 1) :
    (r-a.val)/(1-a.val) ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < 1-a.val := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr har) hden.le,
    (div_le_one hden).mpr (by linarith)⟩

theorem relative_time_le_half (a : Time) {r : ℝ}
    (ha : a.val ≤ 1/2) (hr : r ≤ 1/2) : (r-a.val)/(1-a.val) ≤ 1/2 := by
  apply (div_le_iff₀ (by linarith : 0 < 1-a.val)).mpr
  nlinarith [a.property.1]

theorem futurePath_relative (z : SinglePath) (a : Time) {r : ℝ}
    (ha : a.val ≤ 1/2) (har : a.val ≤ r) (hr : r ≤ 1) :
    futurePath z a (clampTime ((r-a.val)/(1-a.val))) = z (clampTime r) := by
  have hm := relative_time_mem a ha har hr
  have hclamp : (clampTime ((r-a.val)/(1-a.val))).val = (r-a.val)/(1-a.val) := by
    simp only [clampTime, max_eq_right hm.1, min_eq_right hm.2]
  change z (clampTime (a.val+(1-a.val)*(clampTime ((r-a.val)/(1-a.val))).val)) = _
  rw [hclamp]
  have heq : a.val+(1-a.val)*((r-a.val)/(1-a.val)) = r := by
    rw [mul_div_cancel₀ _ (by linarith : 1-a.val ≠ 0)]
    ring
  rw [heq]

theorem exitStep_ge (z : SinglePath) (b : Time) : b.val ≤ F2SAN005.exitStep (z,b) := by
  apply le_csInf (F2SAN005.exitStepSet_nonempty (z,b))
  intro r hr
  rcases hr with hr | hr
  · exact hr.1
  · simpa only [Set.mem_singleton_iff.mp hr] using b.property.2

theorem exitTime_succ_step (z : SinglePath) (n : ℕ) :
    exitTime z (n+1) = F2SAN005.exitStep
      (z, ⟨exitTime z n, F2SAN005.exitTime_mem_time z n⟩) := by
  have hc := F2SAN005.clampTime_eq
    (⟨exitTime z n, F2SAN005.exitTime_mem_time z n⟩ : Time)
  simp only [exitTime, F2SAN005.exitStep, F2SAN005.exitStepSet, hc]

theorem exitStep_future (z : SinglePath) (a b : Time)
    (ha : a.val ≤ 1/2) (hab : a.val ≤ b.val)
    (he : F2SAN005.exitStep (z,b) ≤ 1/2) :
    F2SAN005.exitStep (futurePath z a,
      ⟨(b.val-a.val)/(1-a.val), relative_time_mem a ha hab b.property.2⟩) =
      (F2SAN005.exitStep (z,b)-a.val)/(1-a.val) := by
  let E := F2SAN005.exitStep (z,b)
  have hden : 0 < 1-a.val := by linarith
  have hge : b.val ≤ E := exitStep_ge z b
  have hEa : a.val ≤ E := hab.trans hge
  have hE1 : E ≤ 1 := he.trans (by norm_num)
  let B : Time := ⟨(b.val-a.val)/(1-a.val), relative_time_mem a ha hab b.property.2⟩
  let e : ℝ := (E-a.val)/(1-a.val)
  have he0 : 0 ≤ e := (relative_time_mem a ha hEa hE1).1
  have hehalf : e ≤ 1/2 := relative_time_le_half a ha he
  have hB : futurePath z a B = z b := by
    have h := futurePath_relative z a ha hab b.property.2
    change futurePath z a (clampTime B.val) = z (clampTime b.val) at h
    simpa only [F2SAN005.clampTime_eq] using h
  have hE : futurePath z a (clampTime e) = z (clampTime E) :=
    futurePath_relative z a ha hEa hE1
  have hmE : b.val ≤ E ∧ E ≤ 1/2 ∧ 1 ≤ ‖z (clampTime E)-z b‖ := by
    have hm := (F2SAN005.exitStepSet_compact (z,b)).sInf_mem
      (F2SAN005.exitStepSet_nonempty (z,b))
    rcases hm with hm | hm
    · exact hm
    · have hbad : E = 1 := hm
      linarith
  apply le_antisymm
  · apply (F2SAN005.exitStep_le_iff (futurePath z a, B) e (by linarith)).mpr
    refine ⟨⟨e, he0, hehalf⟩, ?_, le_rfl, ?_⟩
    · exact (div_le_div_iff_of_pos_right hden).mpr (sub_le_sub_right hge a.val)
    · simpa only [hE, hB] using hmE.2.2
  · apply le_csInf (F2SAN005.exitStepSet_nonempty (futurePath z a,B))
    intro x hx
    rcases hx with hx | hx
    · have hx0 : 0 ≤ x := B.property.1.trans hx.1
      have hx1 : x ≤ 1 := hx.2.1.trans (by norm_num)
      let v : ℝ := a.val+(1-a.val)*x
      have hX : futurePath z a (clampTime x) = z (clampTime v) := by
        have hclamp : (clampTime x).val = x := by
          simp only [clampTime, max_eq_right hx0, min_eq_right hx1]
        change z (clampTime (a.val+(1-a.val)*(clampTime x).val)) = _
        rw [hclamp]
      have hvb : b.val ≤ v := by
        have hh := (div_le_iff₀ hden).mp hx.1
        dsimp [v]
        linarith
      have hEv : E ≤ v := by
        by_cases hvhalf : v ≤ 1/2
        · apply csInf_le (F2SAN005.exitStepSet_compact (z,b)).bddBelow
          apply Or.inl
          refine ⟨hvb, hvhalf, ?_⟩
          simpa only [hX, hB] using hx.2.2
        · exact he.trans (le_of_not_ge hvhalf)
      apply (div_le_iff₀ hden).mpr
      dsimp [v] at hEv
      linarith
    · have hx1 : x = 1 := hx
      rw [hx1]
      exact hehalf.trans (by norm_num)

theorem exitTime_future (z : SinglePath) (a : Time)
    (ha : a.val = exitTime z 1) (ha2 : a.val ≤ 1/2) (k : ℕ) :
    exitTime z (k+1) ≤ 1/2 →
      exitTime (futurePath z a) k = (exitTime z (k+1)-a.val)/(1-a.val) := by
  induction k with
  | zero =>
    intro _
    simp [exitTime, ha]
  | succ k ih =>
    intro hk
    have hkprev : exitTime z (k+1) ≤ 1/2 :=
      (exitTime_monotone z (by omega : k+1 ≤ (k+1)+1)).trans hk
    have hp := ih hkprev
    let b : Time := ⟨exitTime z (k+1), F2SAN005.exitTime_mem_time z (k+1)⟩
    have hab : a.val ≤ b.val := by
      rw [ha]
      exact exitTime_monotone z (by omega)
    have hnext : F2SAN005.exitStep (z,b) ≤ 1/2 := by
      rw [← exitTime_succ_step z (k+1)]
      exact hk
    have hstep := exitStep_future z a b ha2 hab hnext
    rw [exitTime_succ_step (futurePath z a) k]
    have htime :
        (⟨exitTime (futurePath z a) k, F2SAN005.exitTime_mem_time (futurePath z a) k⟩ : Time) =
        ⟨(b.val-a.val)/(1-a.val), relative_time_mem a ha2 hab b.property.2⟩ :=
      Subtype.ext hp
    rw [htime, hstep, ← exitTime_succ_step z (k+1)]

theorem firstExitStop_val_of_exit (z : SinglePath) (hfirst : exitTime z 1 ≤ 1/2) :
    (firstExitStop z).val = exitTime z 1 := by
  have hm := F2SAN005.exitTime_mem_time z 1
  change min 1 (max 0 (min (exitTime z 1) (1/2))) = exitTime z 1
  rw [min_eq_left hfirst, max_eq_right hm.1, min_eq_right hm.2]

theorem exitWeight_restart_le (s u : ℝ) (k : ℕ) (z : SinglePath) :
    exitWeight s u (k+1) z ≤ exitWeight s u 1 z *
      exitWeight s (u*(1-(firstExitStop z).val)) k (futurePath z (firstExitStop z)) := by
  by_cases hk : exitTime z (k+1) ≤ 1/2
  · have hfirst : exitTime z 1 ≤ 1/2 :=
      (exitTime_monotone z (by omega : 1 ≤ k+1)).trans hk
    let a := firstExitStop z
    have ha : a.val = exitTime z 1 := firstExitStop_val_of_exit z hfirst
    have ha2 : a.val ≤ 1/2 := ha ▸ hfirst
    have hcov := exitTime_future z a ha ha2 k hk
    have hf : exitTime (futurePath z a) k ≤ 1/2 := by
      rw [hcov]
      exact relative_time_le_half a ha2 hk
    have ht : exitTime z (k+1) = a.val+(1-a.val)*exitTime (futurePath z a) k := by
      rw [hcov, mul_div_cancel₀ _ (by linarith : 1-a.val ≠ 0)]
      ring
    change exitWeight s u (k+1) z ≤ exitWeight s u 1 z *
      exitWeight s (u*(1-a.val)) k (futurePath z a)
    simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, ite_eq_left hk,
      ite_eq_left hfirst, ite_eq_left hf]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply le_of_eq
    congr 2
    rw [ht, ← ha]
    ring
  · simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, hk, ite_false]
    exact bot_le

def restartFactor (s u : ℝ) (p : Time × SinglePath) : ℝ≥0∞ :=
  {p : Time × SinglePath | 1 ≤ ‖p.2 p.1-p.2 0‖}.indicator
    (fun p => ENNReal.ofReal (Real.exp (-s*u*p.1.val))) p

theorem restartFactor_measurable (s u : ℝ) : Measurable (restartFactor s u) := by
  apply Measurable.indicator
  · fun_prop
  · apply IsClosed.measurableSet
    apply isClosed_le continuous_const
    fun_prop

theorem firstExitStop_crossing (z : SinglePath) :
    1 ≤ ‖z (firstExitStop z)-z 0‖ ↔ exitTime z 1 ≤ 1/2 := by
  have heq : exitTime z 1 = F2SAN005.exitStep (z, (0 : Time)) := by
    simp [exitTime, F2SAN005.exitStep, F2SAN005.exitStepSet, clampTime]
  constructor
  · intro hn
    rw [heq]
    apply (F2SAN005.exitStep_le_iff (z,(0 : Time)) (1/2) (by norm_num)).mpr
    refine ⟨⟨(firstExitStop z).val, (firstExitStop z).property.1, ?_⟩,
      (firstExitStop z).property.1, ?_, ?_⟩
    · have he0 := (F2SAN005.exitTime_mem_time z 1).1
      change min 1 (max 0 (min (exitTime z 1) (1/2))) ≤ 1/2
      rw [max_eq_right (le_min he0 (by norm_num))]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · have he0 := (F2SAN005.exitTime_mem_time z 1).1
      change min 1 (max 0 (min (exitTime z 1) (1/2))) ≤ 1/2
      rw [max_eq_right (le_min he0 (by norm_num))]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · simpa only [F2SAN005.clampTime_eq] using hn
  · intro hfirst
    have hm := (F2SAN005.exitStepSet_compact (z,(0 : Time))).sInf_mem
      (F2SAN005.exitStepSet_nonempty (z,(0 : Time)))
    change F2SAN005.exitStep (z,(0 : Time)) ∈ F2SAN005.exitStepSet (z,(0 : Time)) at hm
    rw [← heq] at hm
    rcases hm with hm | hm
    · have ht : clampTime (exitTime z 1) = firstExitStop z := by
        apply Subtype.ext
        rw [firstExitStop_val_of_exit z hfirst]
        have he := F2SAN005.exitTime_mem_time z 1
        change min 1 (max 0 (exitTime z 1)) = exitTime z 1
        rw [max_eq_right he.1, min_eq_right he.2]
      simpa only [ht] using hm.2.2
    · have hbad : exitTime z 1 = 1 := hm
      linarith

theorem restartFactor_stoppingData (s u : ℝ) (z : SinglePath) :
    restartFactor s u (firstExitStop z, stoppedPath z (firstExitStop z)) =
      exitWeight s u 1 z := by
  have ha0 := (firstExitStop z).property.1
  have hself : stoppedPath z (firstExitStop z) (firstExitStop z) = z (firstExitStop z) := by
    simp only [stoppedPath, ContinuousMap.coe_mk, min_self, F2SAN005.clampTime_eq]
  have hzero : stoppedPath z (firstExitStop z) 0 = z 0 := by
    change z (clampTime (min 0 (firstExitStop z).val)) = z 0
    rw [min_eq_left ha0]
    exact congrArg z (F2SAN005.clampTime_eq (0 : Time))
  simp only [restartFactor, Set.indicator, Set.mem_ofPred_eq, hself, hzero,
    firstExitStop_crossing]
  by_cases he : exitTime z 1 ≤ 1/2
  · simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, he, ite_true,
      firstExitStop_val_of_exit z he]
  · simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, he, ite_false]

end SFLean.Full.W.AMM10

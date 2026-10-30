module

public import SFLean.W.F2SAN005.Algebra
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (Time)
open SFLean.Full.Thermal.Slab

def exitStepSet (p : SinglePath × Time) : Set ℝ :=
  {a | (p.2 : ℝ) ≤ a ∧ a ≤ 1 / 2 ∧
    1 ≤ ‖p.1 (clampTime a) - p.1 p.2‖} ∪ {1}

def exitStep (p : SinglePath × Time) : ℝ := sInf (exitStepSet p)

theorem exitStepSet_nonempty (p : SinglePath × Time) : (exitStepSet p).Nonempty :=
  ⟨1, Or.inr rfl⟩

theorem exitStepSet_compact (p : SinglePath × Time) : IsCompact (exitStepSet p) := by
  have hc : IsClosed {a : ℝ | (p.2 : ℝ) ≤ a ∧ a ≤ 1 / 2 ∧
      1 ≤ ‖p.1 (clampTime a) - p.1 p.2‖} := by
    apply (isClosed_le continuous_const continuous_id).inter
    apply (isClosed_le continuous_id continuous_const).inter
    have hn : Continuous (fun a : ℝ => ‖p.1 (clampTime a) - p.1 p.2‖) := by
      unfold clampTime
      fun_prop
    exact isClosed_le continuous_const hn
  have hs : {a : ℝ | (p.2 : ℝ) ≤ a ∧ a ≤ 1 / 2 ∧
      1 ≤ ‖p.1 (clampTime a) - p.1 p.2‖} ⊆ Icc 0 (1 / 2 : ℝ) :=
    fun _ h => ⟨p.2.property.1.trans h.1, h.2.1⟩
  exact (isCompact_Icc.of_isClosed_subset hc hs).union isCompact_singleton

theorem exitStep_mem_time (p : SinglePath × Time) : exitStep p ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csInf (exitStepSet_nonempty p) ?_,
    csInf_le (exitStepSet_compact p).bddBelow (Or.inr rfl)⟩
  intro a ha
  rcases ha with ha | ha
  · exact p.2.property.1.trans ha.1
  · simpa only [mem_singleton_iff.mp ha] using (zero_le_one : (0 : ℝ) ≤ 1)

theorem exitStep_le_iff (p : SinglePath × Time) (b : ℝ) (hb : b < 1) :
    exitStep p ≤ b ↔ ∃ a : Icc (0 : ℝ) (1 / 2),
      (p.2 : ℝ) ≤ a.val ∧ a.val ≤ b ∧ 1 ≤ ‖p.1 (clampTime a.val) - p.1 p.2‖ := by
  constructor
  · intro h
    have hm := (exitStepSet_compact p).sInf_mem (exitStepSet_nonempty p)
    rcases hm with hm | hm
    · exact ⟨⟨exitStep p, ⟨(exitStep_mem_time p).1, hm.2.1⟩⟩, hm.1, h, hm.2.2⟩
    · have heq : exitStep p = 1 := hm
      exact (hb.not_ge (heq ▸ h)).elim
  · rintro ⟨a, ha, hab, hn⟩
    exact (csInf_le (exitStepSet_compact p).bddBelow
      (Or.inl ⟨ha, a.property.2, hn⟩)).trans hab

theorem lowerSemicontinuous_exitStep : LowerSemicontinuous exitStep := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro b
  by_cases hb : 1 ≤ b
  · have heq : exitStep ⁻¹' Iic b = univ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (exitStep_mem_time p).2.trans hb
    rw [heq]
    exact isClosed_univ
  · have heq : exitStep ⁻¹' Iic b =
        Prod.fst '' {v : (SinglePath × Time) × Icc (0 : ℝ) (1 / 2) |
          (v.1.2 : ℝ) ≤ v.2.val ∧ v.2.val ≤ b ∧
            1 ≤ ‖v.1.1 (clampTime v.2.val) - v.1.1 v.1.2‖} := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq]
      rw [exitStep_le_iff p b (lt_of_not_ge hb)]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨(p, a), ha, rfl⟩
      · rintro ⟨⟨p', a⟩, ha, heq⟩
        change p' = p at heq
        subst p'
        exact ⟨a, ha⟩
    rw [heq]
    apply isClosedMap_fst_of_compactSpace
    have h₁ : IsClosed {v : (SinglePath × Time) × Icc (0 : ℝ) (1 / 2) |
        (v.1.2 : ℝ) ≤ v.2.val} := isClosed_le (by fun_prop) (by fun_prop)
    have h₂ : IsClosed {v : (SinglePath × Time) × Icc (0 : ℝ) (1 / 2) |
        v.2.val ≤ b} := isClosed_le (by fun_prop) continuous_const
    have hd : Continuous (fun v : (SinglePath × Time) × Icc (0 : ℝ) (1 / 2) =>
        ‖v.1.1 (clampTime v.2.val) - v.1.1 v.1.2‖) := by
      unfold clampTime
      fun_prop
    exact h₁.inter (h₂.inter (isClosed_le continuous_const hd))

theorem measurable_exitStep : Measurable exitStep := lowerSemicontinuous_exitStep.measurable

theorem clampTime_eq (t : Time) : clampTime t.val = t := by
  apply Subtype.ext
  change min 1 (max 0 t.val) = t.val
  rw [max_eq_right t.property.1, min_eq_right t.property.2]

theorem exitTime_mem_time (z : SinglePath) (n : ℕ) : exitTime z n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    have h := exitStep_mem_time (z, ⟨exitTime z n, ih⟩)
    have heq := clampTime_eq (⟨exitTime z n, ih⟩ : Time)
    simpa only [exitStep, exitStepSet, exitTime, heq] using h

theorem measurable_exitTime (n : ℕ) : Measurable (fun z : SinglePath => exitTime z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hf : Measurable (fun z : SinglePath =>
        (z, (⟨exitTime z n, exitTime_mem_time z n⟩ : Time))) :=
      measurable_id.prodMk ih.subtype_mk
    convert measurable_exitStep.comp hf using 1
    funext z
    have heq := clampTime_eq (⟨exitTime z n, exitTime_mem_time z n⟩ : Time)
    simp only [Function.comp_apply, exitStep, exitStepSet, exitTime, heq]

theorem nat_sInf_eq_succ_iff (s : Set ℕ) (k : ℕ) :
    sInf s = k + 1 ↔ k + 1 ∈ s ∧ ∀ n ≤ k, n ∉ s := by
  constructor
  · intro h
    refine ⟨h ▸ Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h), ?_⟩
    intro n hn
    exact Nat.notMem_of_lt_sInf (h ▸ Nat.lt_succ_of_le hn)
  · rintro ⟨hk, hsmall⟩
    apply le_antisymm (Nat.sInf_le hk)
    by_contra h
    exact hsmall (sInf s) (by omega) (Nat.sInf_mem ⟨k + 1, hk⟩)

theorem measurable_nat_sInf {X : Type*} [MeasurableSpace X] (p : X → ℕ → Prop)
    (hp : ∀ n, MeasurableSet {x | p x n}) : Measurable (fun x => sInf {n | p x n}) := by
  suffices ∀ k : ℕ, MeasurableSet {x | sInf {n | p x n} = k} from
    measurable_to_nat (fun x => this _)
  intro k
  cases k with
  | zero =>
    have heq : {x | sInf {n | p x n} = 0} = {x | p x 0} ∪ ⋂ n, {x | ¬p x n} := by
      ext x
      simp only [mem_ofPred_eq, Nat.sInf_eq_zero, mem_union, mem_iInter, eq_empty_iff_forall_notMem]
    rw [heq]
    exact (hp 0).union (MeasurableSet.iInter (fun n => (hp n).compl))
  | succ k =>
    have heq : {x | sInf {n | p x n} = k + 1} =
        {x | p x (k + 1)} ∩ ⋂ n : ℕ, ⋂ (_ : n ≤ k), {x | ¬p x n} := by
      ext x
      simp only [mem_ofPred_eq, nat_sInf_eq_succ_iff, mem_inter_iff, mem_iInter]
    rw [heq]
    exact (hp (k + 1)).inter (MeasurableSet.iInter (fun n =>
      MeasurableSet.iInter (fun _ => (hp n).compl)))

theorem measurable_halfExitCount : Measurable halfExitCount := by
  exact (measurable_nat_sInf (fun z n => (1 / 2 : ℝ) < exitTime z n)
    (fun n => measurableSet_lt measurable_const (measurable_exitTime n))).sub measurable_const

theorem continuous_reversed : Continuous reversed := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time => p.1 (clampTime (1 - p.2.val)))
  unfold clampTime
  fun_prop

theorem measurable_exitCount : Measurable exitCount :=
  measurable_halfExitCount.add (measurable_halfExitCount.comp continuous_reversed.measurable)

end SFLean.Full.W.F2SAN005

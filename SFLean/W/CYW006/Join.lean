module

public import SFLean.Full.Cycles.Measurability
public import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

namespace SFLean.Full.W.CYW006
open SFLean.Full.Cycles SFLean.Full.Defs.Paths Set

/-- The local time on a fixed leg, extended by clamping to the time interval. -/
def legTime (m j : ℕ) (u : Time) : Time :=
  ⟨max 0 (min 1 ((m : ℝ) * u.val - j)),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem legTime_continuous (m j : ℕ) : Continuous (legTime m j) := by
  unfold legTime
  fun_prop

theorem segment_bounds (m : ℕ) (hm : 0 < m) (u : Time) :
    segmentIndex m u < m ∧
    (segmentIndex m u : ℝ) ≤ (m : ℝ) * u.val ∧
    (m : ℝ) * u.val ≤ (segmentIndex m u : ℝ) + 1 := by
  have hnonneg : 0 ≤ (m : ℝ) * u.val := mul_nonneg (Nat.cast_nonneg _) u.property.1
  have hmax : (m : ℝ) * u.val ≤ m := by
    nlinarith [u.property.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm (by decide)), ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hnonneg)
  · unfold segmentIndex
    rcases le_total (m - 1) ⌊(m : ℝ) * u.val⌋₊ with h | h
    · rw [min_eq_left h, Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
      exact hmax
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le

theorem rotate_next {m : ℕ} (j : Fin m) (h : j.val + 1 < m) :
    finRotate m j = ⟨j.val + 1, h⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact finRotate_of_lt (by omega)

theorem joinEval_on_leg {m : ℕ} (hm : 0 < m) (L : Length)
    (x : ConfigurationPath m L) (hx : cyclicEndpoints m L x) (j : Fin m) (u : Time)
    (hu : (j.val : ℝ) ≤ (m : ℝ) * u.val ∧
      (m : ℝ) * u.val ≤ (j.val : ℝ) + 1) :
    joinEval m L x u = x (legTime m j.val u) j := by
  have hb := segment_bounds m hm u
  have hlo : j.val ≤ segmentIndex m u :=
    le_min (by omega) (Nat.le_floor hu.1)
  have hhi : segmentIndex m u ≤ j.val + 1 :=
    (min_le_right _ _).trans (Nat.floor_le_of_le (by exact_mod_cast hu.2))
  by_cases hk : segmentIndex m u = j.val
  · simp only [joinEval, dite_eq_left hm]
    have ht : segmentTime m u = legTime m j.val u := by
      apply Subtype.ext
      simp [segmentTime, legTime, hk]
    rw [ht]
    exact congrArg (fun q : Fin m => x (legTime m j.val u) q) (Fin.ext hk)
  · have hk : segmentIndex m u = j.val + 1 := by omega
    have hr : (m : ℝ) * u.val = (j.val : ℝ) + 1 := by
      have := hb.2.1
      rw [hk, Nat.cast_add, Nat.cast_one] at this
      linarith [hu.2]
    have ht : segmentTime m u = zeroTime := by
      apply Subtype.ext
      simp [segmentTime, zeroTime, hr, hk, Nat.cast_add, Nat.cast_one]
    have hjt : legTime m j.val u = oneTime := by
      apply Subtype.ext
      simp [legTime, oneTime, hr]
    have hnext : j.val + 1 < m := by omega
    simp only [joinEval, dite_eq_left hm, ht, hjt]
    have hi : (⟨segmentIndex m u, hb.1⟩ : Fin m) = finRotate m j := by
      rw [rotate_next j hnext]
      exact Fin.ext hk
    rw [hi]
    exact (hx j).symm

theorem JoinContinuityStatement_holds : SFLean.Full.Cycles.JoinContinuityStatement := by
  intro m L x hx
  by_cases hm : 0 < m
  · let s : Fin m → Set Time := fun j =>
      {u | (j.val : ℝ) ≤ (m : ℝ) * u.val ∧ (m : ℝ) * u.val ≤ (j.val : ℝ) + 1}
    apply (locallyFinite_of_finite s).continuous
    · apply Set.eq_univ_of_forall
      intro u
      have hb := segment_bounds m hm u
      exact Set.mem_iUnion.mpr ⟨⟨segmentIndex m u, hb.1⟩, hb.2⟩
    · intro j
      have hc : Continuous (fun u : Time => (m : ℝ) * u.val) := by fun_prop
      have hleft : IsClosed {u : Time | (j.val : ℝ) ≤ (m : ℝ) * u.val} :=
        isClosed_le continuous_const hc
      have hright : IsClosed {u : Time | (m : ℝ) * u.val ≤ (j.val : ℝ) + 1} :=
        isClosed_le hc continuous_const
      exact hleft.inter hright
    · intro j
      have hc : Continuous (fun u : Time => x (legTime m j.val u) j) := by
        exact (continuous_apply j).comp (x.continuous.comp (legTime_continuous m j.val))
      apply hc.continuousOn.congr
      intro u hu
      exact joinEval_on_leg hm L x hx j u hu
  · change Continuous (fun u : Time => joinEval m L x u)
    simpa only [joinEval, dite_eq_right hm] using
      (continuous_const : Continuous (fun _ : Time => (0 : Torus L)))

theorem JoinEndpointsStatement_holds : SFLean.Full.Cycles.JoinEndpointsStatement := by
  intro hc m hm L x hx
  constructor
  · rw [joinLoop_apply hc m L x hx zeroTime,
      joinEval_on_leg hm L x hx ⟨0, hm⟩ zeroTime (by simp [zeroTime])]
    have ht : legTime m 0 zeroTime = zeroTime := by
      apply Subtype.ext
      simp [legTime, zeroTime]
    exact congrArg (fun t => x t ⟨0, hm⟩) ht
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [joinLoop_apply hc (n+1) L x hx oneTime,
      joinEval_on_leg hm L x hx (Fin.last n) oneTime (by simp [oneTime])]
    have ht : legTime (n+1) (Fin.last n).val oneTime = oneTime := by
      apply Subtype.ext
      simp [legTime, oneTime, Nat.cast_add]
    rw [ht, hx (Fin.last n), finRotate_last]
    rfl

end SFLean.Full.W.CYW006

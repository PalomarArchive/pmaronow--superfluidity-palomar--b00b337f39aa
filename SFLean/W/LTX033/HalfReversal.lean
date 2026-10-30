module

public import SFLean.Full.Torus.InsertionNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.LTX033

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem reverseTime_reverse (s : Time) : reverseTime (reverseTime s) = s := by
  apply Subtype.ext
  change 1 - (1 - s.val) = s.val
  ring

theorem reverseTime_zero : reverseTime zeroTime = oneTime := by
  apply Subtype.ext
  norm_num [reverseTime, zeroTime, oneTime]

theorem reverseTime_one : reverseTime oneTime = zeroTime := by
  apply Subtype.ext
  norm_num [reverseTime, zeroTime, oneTime]

theorem reversePath_reverse (p : SlabParams) (ω : RowPath p) :
    reversePath p (reversePath p ω) = ω := by
  apply ContinuousMap.ext
  intro s
  change ω (reverseTime (reverseTime s)) = ω s
  rw [reverseTime_reverse]

theorem lift_difference_reverse (p : SlabParams) (ω : RowPath p) (u v : Time) :
    lift p (reversePath p ω) u - lift p (reversePath p ω) v =
      lift p ω (reverseTime u) - lift p ω (reverseTime v) := by
  have hω : isLift (side p) ω (lift p ω) :=
    Classical.epsilon_spec (lift_exists (side p) ω)
  have hr : isLift (side p) (reversePath p ω) (lift p (reversePath p ω)) :=
    Classical.epsilon_spec (lift_exists (side p) (reversePath p ω))
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  ext c
  have hc (s : Time) :
      ((lift p (reversePath p ω) s c - lift p ω (reverseTime s) c : ℝ) :
        AddCircle (side p).val) = 0 := by
    rw [AddCircle.coe_sub, hr s c, hω (reverseTime s) c]
    exact sub_self _
  have hh := (AddCircle.isCoveringMap_coe (side p).val).const_of_comp
    (show Continuous (fun s : Time =>
      lift p (reversePath p ω) s c - lift p ω (reverseTime s) c) by
        unfold reverseTime
        fun_prop)
    (fun s t => (hc s).trans (hc t).symm) u v
  change lift p (reversePath p ω) u c - lift p (reversePath p ω) v c =
    lift p ω (reverseTime u) c - lift p ω (reverseTime v) c
  linarith

theorem diameterOn_reverse (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    diameterOn p (reversePath p ω) A = diameterOn p ω (reverseTime ⁻¹' A) := by
  unfold diameterOn
  congr 1
  ext d
  constructor
  · rintro ⟨u, hu, v, hv, hd⟩
    refine ⟨reverseTime u, ?_, reverseTime v, ?_, ?_⟩
    · simpa only [mem_preimage, reverseTime_reverse] using hu
    · simpa only [mem_preimage, reverseTime_reverse] using hv
    · simpa only [lift_difference_reverse] using hd
  · rintro ⟨u, hu, v, hv, hd⟩
    refine ⟨reverseTime u, hu, reverseTime v, hv, ?_⟩
    simpa only [lift_difference_reverse, reverseTime_reverse] using hd

def mirror (m k : ℕ) : ℕ := 2 * m - 1 - k

theorem mirror_involutive (m k : ℕ) (hk : k < 2 * m) :
    mirror m (mirror m k) = k := by
  unfold mirror
  omega

theorem mirror_first (m k : ℕ) (hk : k ∈ Finset.range m) :
    mirror m k ∈ Finset.Ico m (2 * m) := by
  simp only [Finset.mem_range, Finset.mem_Ico, mirror] at *
  omega

theorem mirror_last (m k : ℕ) (hk : k ∈ Finset.Ico m (2 * m)) :
    mirror m k ∈ Finset.range m := by
  simp only [Finset.mem_range, Finset.mem_Ico, mirror] at *
  omega

theorem meshWindow_reverse (p : SlabParams) (k : ℕ) (hk : k < 2 * mt p) :
    reverseTime ⁻¹' meshWindow p k = meshWindow p (mirror (mt p) k) := by
  have hm : 0 < (mt p : ℝ) := by exact_mod_cast (by omega : 0 < mt p)
  have hd : 0 < 2 * (mt p : ℝ) := by positivity
  have hidx : k + mirror (mt p) k + 1 = 2 * mt p := by unfold mirror; omega
  have hidx' : (k : ℝ) + (mirror (mt p) k : ℝ) + 1 = 2 * (mt p : ℝ) := by
    exact_mod_cast hidx
  ext s
  change ((k : ℝ) / (2 * mt p) ≤ 1 - s.val ∧
    1 - s.val ≤ (k + 1 : ℕ) / (2 * (mt p : ℝ))) ↔ _
  simp only [meshWindow, mem_ofPred_eq, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ hd, le_div_iff₀ hd]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem oscillation_reverse (p : SlabParams) (ω : RowPath p) (k : ℕ)
    (hk : k < 2 * mt p) :
    oscillation p (reversePath p ω) k = oscillation p ω (mirror (mt p) k) := by
  unfold SFLean.Full.Torus.oscillation
  rw [diameterOn_reverse, meshWindow_reverse p k hk]

theorem lastWindow_reverse (p : SlabParams) :
    reverseTime ⁻¹' lastWindow p = firstWindow p := by
  ext s
  change 1 - (D p)⁻¹ / (2 * p.t.val) ≤ 1 - s.val ↔
    s.val ≤ (D p)⁻¹ / (2 * p.t.val)
  constructor <;> intro h <;> linarith

theorem sum_mirror (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico m (2 * m), f (mirror m k)) =
      ∑ k ∈ Finset.range m, f k := by
  by_cases hm : m = 0
  · subst m
    simp
  · have h : 2 * m - 1 + 1 = 2 * m := by omega
    simpa only [mirror, h, Nat.sub_self, show 2 * m - m = m by omega,
      Nat.Ico_zero_eq_range] using
      (Finset.sum_Ico_reflect f m (show 2 * m ≤ 2 * m - 1 + 1 by omega))

theorem halfMinus_reverse (p : SlabParams) (y : Torus (side p)) (ω : RowPath p) :
    halfMinus p y ω ↔ halfPlus p y (reversePath p ω) := by
  have hend : reversePath p ω oneTime = ω zeroTime := by
    change ω (reverseTime oneTime) = ω zeroTime
    rw [reverseTime_one]
  have hrange : (∀ s : Time, s.val ≤ 1/2 →
      ‖lift p ω s - lift p ω zeroTime‖ ≤ 20) ↔
      (∀ s : Time, 1/2 ≤ s.val →
        ‖lift p (reversePath p ω) s - lift p (reversePath p ω) oneTime‖ ≤ 20) := by
    constructor
    · intro h s hs
      rw [lift_difference_reverse, reverseTime_one]
      exact h (reverseTime s) (by change 1 - s.val ≤ 1/2; linarith)
    · intro h s hs
      have hh := h (reverseTime s) (by change 1/2 ≤ 1 - s.val; linarith)
      simpa only [lift_difference_reverse, reverseTime_reverse, reverseTime_one] using hh
  have hmax : (∀ k ∈ Finset.range (mt p), oscillation p ω k ≤ D p ^ (1/12 : ℝ)) ↔
      (∀ k ∈ Finset.Ico (mt p) (2 * mt p),
        oscillation p (reversePath p ω) k ≤ D p ^ (1/12 : ℝ)) := by
    constructor
    · intro h k hk
      rw [oscillation_reverse p ω k (Finset.mem_Ico.mp hk).2]
      exact h _ (mirror_last _ _ hk)
    · intro h k hk
      have hm := mirror_first _ _ hk
      have hh := h _ hm
      rw [oscillation_reverse p ω _ (Finset.mem_Ico.mp hm).2,
        mirror_involutive _ _ (by have := Finset.mem_range.mp hk; omega)] at hh
      exact hh
  have hsum : (∑ k ∈ Finset.Ico (mt p) (2 * mt p),
      (1 + oscillation p (reversePath p ω) k)^3) =
      ∑ k ∈ Finset.range (mt p), (1 + oscillation p ω k)^3 := by
    calc
      _ = ∑ k ∈ Finset.Ico (mt p) (2 * mt p),
          (1 + oscillation p ω (mirror (mt p) k))^3 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [oscillation_reverse p ω k (Finset.mem_Ico.mp hk).2]
      _ = _ := sum_mirror (mt p) (fun k => (1 + oscillation p ω k)^3)
  simp only [halfMinus, halfPlus, hend, ← hrange, ← hmax, hsum,
    diameterOn_reverse, lastWindow_reverse]

end SFLean.Full.W.LTX033

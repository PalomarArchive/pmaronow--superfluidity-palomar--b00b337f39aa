module

public import SFLean.Full.Slabs.Concatenation
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.SLW008

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def cutTime {J : ℕ} (s : Fin J → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin J, if j.val < n then s j else 0

theorem cutTime_zero {J : ℕ} (s : Fin J → ℝ) : cutTime s 0 = 0 := by
  simp [cutTime]

theorem cutTime_total {J : ℕ} (s : Fin J → ℝ) : cutTime s J = ∑ j, s j := by
  simp [cutTime]

theorem cutTime_succ {J : ℕ} (s : Fin J → ℝ) (j : Fin J) :
    cutTime s (j.val + 1) = cutTime s j.val + s j := by
  have hterm (k : Fin J) :
      (if k.val < j.val + 1 then s k else 0) =
        (if k.val < j.val then s k else 0) + if k = j then s j else 0 := by
    by_cases h : k = j
    · subst k
      simp
    · have hne : k.val ≠ j.val := fun hk => h (Fin.ext hk)
      by_cases hlt : k.val < j.val <;> simp [h, hlt, show (k.val < j.val + 1) ↔ k.val < j.val by omega]
  simp only [cutTime, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem cutTime_mono {J : ℕ} (s : Fin J → ℝ) (hs : ∀ j, 0 ≤ s j) :
    Monotone (cutTime s) := by
  intro m n hmn
  apply Finset.sum_le_sum
  intro j _
  by_cases hm : j.val < m
  · simp [hm, lt_of_lt_of_le hm hmn]
  · by_cases hn : j.val < n <;> simp [hm, hn, hs]

theorem clampTime_self (u : Time) : clampTime u.val = u := by
  apply Subtype.ext
  exact (congrArg (max 0) (min_eq_right u.property.2)).trans (max_eq_right u.property.1)

theorem continuous_clampTime : Continuous clampTime := by
  unfold clampTime
  fun_prop

variable {Y : Type} [TopologicalSpace Y]

def extendPath (q : C(Time, Y)) (a : ℝ) (s : Duration) : C(ℝ, Y) :=
  q.comp ⟨fun t => clampTime ((t - a) / s.val), by
    exact continuous_clampTime.comp ((continuous_id.sub continuous_const).div_const s.val)⟩

theorem extendPath_apply (q : C(Time, Y)) (a : ℝ) (s : Duration) (u : Time) :
    extendPath q a s (a + s.val * u.val) = q u := by
  change q (clampTime ((a + s.val * u.val - a) / s.val)) = q u
  have h : (a + s.val * u.val - a) / s.val = u.val := by
    field_simp [s.property.ne']
    ring
  rw [h, clampTime_self]

def pasteAt (f g : C(ℝ, Y)) (a : ℝ) (h : f a = g a) : C(ℝ, Y) :=
  ⟨fun t => if t ≤ a then f t else g t,
    f.continuous.if_le g.continuous continuous_id continuous_const (by
      intro t ht
      simpa only [ht] using h)⟩

theorem pasteAt_left (f g : C(ℝ, Y)) (a : ℝ) (h : f a = g a)
    (t : ℝ) (ht : t ≤ a) : pasteAt f g a h t = f t := by
  simp [pasteAt, ht]

theorem pasteAt_right (f g : C(ℝ, Y)) (a : ℝ) (h : f a = g a)
    (t : ℝ) (ht : a ≤ t) : pasteAt f g a h t = g t := by
  by_cases hta : t ≤ a
  · have heq : t = a := le_antisymm hta ht
    subst t
    simpa [pasteAt] using h
  · simp [pasteAt, hta]

theorem finite_pasting {J : ℕ} (s : Fin J → ℝ) (hs : ∀ j, 0 < s j)
    (q : Fin J → C(Time, Y)) (b : ℕ → Y)
    (hstart : ∀ j, q j zeroTime = b j.val)
    (hend : ∀ j, q j oneTime = b (j.val + 1)) :
    ∃ f : C(ℝ, Y), ∀ (j : Fin J) (u : Time),
      f (cutTime s j.val + s j * u.val) = q j u := by
  have hrec : ∀ n, n ≤ J → ∃ f : C(ℝ, Y),
      (∀ j : Fin J, j.val < n → ∀ u : Time,
        f (cutTime s j.val + s j * u.val) = q j u) ∧
      f (cutTime s n) = b n := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨ContinuousMap.const ℝ (b 0), by simp, by simp⟩
    | succ n ih =>
        intro hn
        obtain ⟨f, hf, hb⟩ := ih (by omega)
        let j : Fin J := ⟨n, by omega⟩
        let g := extendPath (q j) (cutTime s n) ⟨s j, hs j⟩
        have hg0 : g (cutTime s n) = b n := by
          simpa [g, zeroTime] using
            (extendPath_apply (q j) (cutTime s n) ⟨s j, hs j⟩ zeroTime).trans (hstart j)
        have hg1 : g (cutTime s (n + 1)) = b (n + 1) := by
          rw [show cutTime s (n + 1) = cutTime s n + s j from cutTime_succ s j]
          simpa [g, oneTime] using
            (extendPath_apply (q j) (cutTime s n) ⟨s j, hs j⟩ oneTime).trans (hend j)
        let f' := pasteAt f g (cutTime s n) (hb.trans hg0.symm)
        refine ⟨f', ?_, ?_⟩
        · intro k hk u
          by_cases hkn : k.val < n
          · have hle : cutTime s k.val + s k * u.val ≤ cutTime s n := by
              have hmono := cutTime_mono s (fun i => (hs i).le) (show k.val + 1 ≤ n by omega)
              rw [cutTime_succ s k] at hmono
              have hmul := mul_le_mul_of_nonneg_left u.property.2 (hs k).le
              linarith
            rw [pasteAt_left f g _ _ _ hle]
            exact hf k hkn u
          · have hkval : k.val = n := by omega
            have hkj : k = j := Fin.ext hkval
            subst k
            rw [pasteAt_right f g _ _ _ (by
              exact le_add_of_nonneg_right (mul_nonneg (hs j).le u.property.1))]
            exact extendPath_apply (q j) (cutTime s n) ⟨s j, hs j⟩ u
        · rw [pasteAt_right f g _ _ _ (by
            rw [show cutTime s (n + 1) = cutTime s n + s j from cutTime_succ s j]
            exact le_add_of_nonneg_right (hs j).le)]
          exact hg1
  obtain ⟨f, hf, _⟩ := hrec J le_rfl
  exact ⟨f, fun j => hf j j.isLt⟩

end SFLean.Full.W.SLW008

module

public import SFLean.Full.Slabs.Elementary
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.SLW010
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem finite_interval_cover (n : ℕ) (d : Fin n → ℝ) (hn : 0 < n)
    (hd : ∀ j, 0 < d j) (r : ℝ) (hr : 0 ≤ r) (hR : r ≤ ∑ j, d j) :
    ∃ (j : Fin n) (u : Time), r = (∑ k, if k.val < j.val then d k else 0) + d j * u.val := by
  induction n with
  | zero => omega
  | succ n ih =>
    let S := ∑ k : Fin n, d k.castSucc
    have hsum : (∑ k, d k) = S + d (Fin.last n) := Fin.sum_univ_castSucc d
    by_cases hinit : r ≤ S
    · by_cases hn0 : n = 0
      · subst n
        have hzero : r = 0 := le_antisymm (by simpa [S] using hinit) hr
        refine ⟨0, zeroTime, ?_⟩
        simp [hzero, zeroTime]
      · obtain ⟨j, u, hu⟩ := ih (fun k => d k.castSucc) (by omega)
          (fun k => hd k.castSucc) hinit
        refine ⟨j.castSucc, u, ?_⟩
        simpa [Fin.sum_univ_castSucc, not_lt.mpr j.isLt.le] using hu
    · have hlow : 0 ≤ (r - S) / d (Fin.last n) :=
        div_nonneg (sub_nonneg.mpr (le_of_not_ge hinit)) (hd _).le
      have hhigh : (r - S) / d (Fin.last n) ≤ 1 :=
        (div_le_one (hd _)).2 (by linarith)
      refine ⟨Fin.last n, ⟨(r-S) / d (Fin.last n), hlow, hhigh⟩, ?_⟩
      have hp : (∑ k : Fin (n+1), if k.val < (Fin.last n).val then d k else 0) = S := by
        simp [Fin.sum_univ_castSucc, S]
      rw [hp]
      dsimp
      field_simp [ne_of_gt (hd _)]
      ring

theorem globalTime_surjective (β δ : Duration) (hle : δ.val ≤ β.val) (t : Time) :
    ∃ (j : Fin (slabCount β δ)) (u : Time), globalTime β δ j u = t := by
  have hs := schedule β δ hle
  have hn : 0 < slabCount β δ := by
    have h := hs.1
    unfold slabCount
    omega
  obtain ⟨j, u, hu⟩ := finite_interval_cover (slabCount β δ)
    (fun j => (slabDuration β δ j).val) hn (fun j => (slabDuration β δ j).property)
    (β.val * t.val) (mul_nonneg β.property.le t.property.1)
    (by rw [hs.2.2.2.1]; exact mul_le_of_le_one_right β.property.le t.property.2)
  refine ⟨j, u, ?_⟩
  apply Subtype.ext
  change max 0 (min 1 ((prefixDuration β δ j + (slabDuration β δ j).val * u.val) / β.val)) = t.val
  rw [show prefixDuration β δ j + (slabDuration β δ j).val * u.val = β.val * t.val
    from hu.symm]
  rw [mul_div_cancel_left₀ _ (ne_of_gt β.property), min_eq_right t.property.2,
    max_eq_right t.property.1]

theorem joins_unique {N : ℕ} {X : Type} [TopologicalSpace X]
    (β δ : Duration) (hle : δ.val ≤ β.val) (p : Pieces N X β δ)
    {x y : SlabPath N X} (hx : Joins β δ p x) (hy : Joins β δ p y) : x = y := by
  ext t i
  obtain ⟨j, u, rfl⟩ := globalTime_surjective β δ hle t
  exact (hx j u i).trans (hy j u i).symm

end SFLean.Full.W.SLW010

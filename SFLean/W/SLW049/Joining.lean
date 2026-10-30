module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SLW049

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def initialSum {J : ℕ} (s : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ k, if k.val < j.val then s k else 0

theorem initialSum_zero {J : ℕ} (s : Fin (J + 1) → ℝ) :
    initialSum s 0 = 0 := by
  simp [initialSum]

theorem initialSum_succ {J : ℕ} (s : Fin (J + 1) → ℝ) (j : Fin J) :
    initialSum s j.succ = s 0 + initialSum (fun k => s k.succ) j := by
  simp [initialSum, Fin.sum_univ_succ]

theorem exists_initialSum_interval {J : ℕ} (hJ : 0 < J) (s : Fin J → ℝ)
    (hs : ∀ j, 0 < s j) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ ∑ j, s j) :
    ∃ j, initialSum s j ≤ t ∧ t ≤ initialSum s j + s j := by
  induction J generalizing t with
  | zero => omega
  | succ J ih =>
    by_cases hfirst : t ≤ s 0
    · exact ⟨0, by simpa [initialSum_zero] using ht, by simpa [initialSum_zero]⟩
    · have htail : t - s 0 ≤ ∑ j : Fin J, s j.succ := by
        rw [Fin.sum_univ_succ] at htop
        linarith
      have hJ' : 0 < J := by
        by_contra h
        have hz : J = 0 := by omega
        subst J
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at htail
        linarith
      obtain ⟨j, hj, hj'⟩ := ih hJ' (fun k => s k.succ) (fun k => hs k.succ)
        (t := t - s 0) (by linarith) htail
      refine ⟨j.succ, ?_, ?_⟩ <;> rw [initialSum_succ] <;> linarith

theorem clampTime_eq (t : Time) : clampTime t.val = t := by
  apply Subtype.ext
  simp [clampTime, min_eq_right t.property.2, max_eq_right t.property.1]

theorem globalTime_cover (hschedule : ScheduleStatement) (β δ : Duration)
    (hle : δ.val ≤ β.val) (t : Time) :
    ∃ (j : Fin (slabCount β δ)) (u : Time), globalTime β δ j u = t := by
  have hJ : 0 < slabCount β δ := by
    have hn := (hschedule β δ hle).1
    unfold slabCount
    omega
  have hsum := (hschedule β δ hle).2.2.2.1
  obtain ⟨j, hj, hj'⟩ := exists_initialSum_interval hJ
    (fun j => (slabDuration β δ j).val) (fun j => (slabDuration β δ j).property)
    (β.val * t.val) (mul_nonneg β.property.le t.property.1)
    (by rw [hsum]; nlinarith [t.property.2, β.property])
  change prefixDuration β δ j ≤ β.val * t.val at hj
  change β.val * t.val ≤ prefixDuration β δ j + (slabDuration β δ j).val at hj'
  let u : Time := ⟨(β.val * t.val - prefixDuration β δ j) / (slabDuration β δ j).val,
    div_nonneg (sub_nonneg.mpr hj) (slabDuration β δ j).property.le,
    (div_le_one (slabDuration β δ j).property).2 (by linarith)⟩
  refine ⟨j, u, ?_⟩
  have heq : (prefixDuration β δ j + (slabDuration β δ j).val * u.val) / β.val =
      t.val := by
    dsimp [u]
    field_simp [(slabDuration β δ j).property.ne', β.property.ne']
    ring
  rw [globalTime, heq, clampTime_eq]

theorem Joins_unique {N : ℕ} {X : Type} [TopologicalSpace X]
    (hschedule : ScheduleStatement) (β δ : Duration) (hle : δ.val ≤ β.val)
    (p : Pieces N X β δ) {x y : SlabPath N X}
    (hx : Joins β δ p x) (hy : Joins β δ p y) : x = y := by
  ext t i
  obtain ⟨j, u, rfl⟩ := globalTime_cover hschedule β δ hle t
  exact (hx j u i).trans (hy j u i).symm

theorem catPath_eq_of_Joins {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (hschedule : ScheduleStatement) (G : Gas N X) (β δ : Duration) (hle : δ.val ≤ β.val)
    (w : Decomposed N X β δ) {x : SlabPath N X} (hx : Joins β δ w.2 x) :
    catPath G β δ w = x := by
  classical
  have he : ∃ y, Joins β δ w.2 y := ⟨x, hx⟩
  rw [catPath, dite_eq_left he]
  exact Joins_unique hschedule β δ hle w.2 he.choose_spec hx

theorem binaryTime_cover (s t : Duration) (v : Time) :
    (∃ u, prefixTime s t u = v) ∨ (∃ u, suffixTime s t u = v) := by
  have hst : 0 < s.val + t.val := add_pos s.property t.property
  by_cases hv : (s.val + t.val) * v.val ≤ s.val
  · left
    let u : Time := ⟨(s.val + t.val) * v.val / s.val,
      div_nonneg (mul_nonneg hst.le v.property.1) s.property.le,
      (div_le_one s.property).2 hv⟩
    refine ⟨u, Subtype.ext ?_⟩
    dsimp [prefixTime, u]
    field_simp [s.property.ne', hst.ne']
  · right
    let u : Time := ⟨((s.val + t.val) * v.val - s.val) / t.val,
      div_nonneg (by linarith) t.property.le,
      (div_le_one t.property).2 (by nlinarith [v.property.2])⟩
    refine ⟨u, Subtype.ext ?_⟩
    dsimp [suffixTime, u]
    field_simp [t.property.ne', hst.ne']
    ring

theorem binaryJoins_unique {N : ℕ} {X : Type} [TopologicalSpace X]
    (s t : Duration) (d e : Slab N X) {x y : SlabPath N X}
    (hx : binaryJoins s t d e x) (hy : binaryJoins s t d e y) : x = y := by
  ext v i
  rcases binaryTime_cover s t v with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact congrFun ((hx.1 u).trans (hy.1 u).symm) i
  · exact (hx.2 u i).trans (hy.2 u i).symm

theorem binaryCat_path_eq_of_binaryJoins {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X)
    (s t : Duration) (d e : Slab N X) {x : SlabPath N X}
    (hx : binaryJoins s t d e x) : (binaryCat G s t d e).2 = x := by
  classical
  have he : ∃ y, binaryJoins s t d e y := ⟨x, hx⟩
  change (if h : ∃ y, binaryJoins s t d e y then h.choose else _) = x
  rw [dite_eq_left he]
  exact binaryJoins_unique s t d e he.choose_spec hx

theorem prefixPermutation_one {N J : ℕ} {X : Type} [TopologicalSpace X]
    (hJ : J = 1) (p : Fin J → Slab N X) (j : Fin J) :
    prefixPermutation p J = codeEquiv (p j).1 := by
  subst J
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [prefixPermutation]

theorem sum_one {J : ℕ} (hJ : J = 1) (s : Fin J → ℝ) (j : Fin J) :
    (∑ k, s k) = s j := by
  subst J
  simp [Subsingleton.elim j (0 : Fin 1)]

theorem globalTime_one (hschedule : ScheduleStatement) (β δ : Duration)
    (hle : δ.val ≤ β.val) (hJ : slabCount β δ = 1)
    (j : Fin (slabCount β δ)) (u : Time) : globalTime β δ j u = u := by
  have hj : j.val = 0 := by omega
  have hs : (slabDuration β δ j).val = β.val :=
    (sum_one hJ (fun k => (slabDuration β δ k).val) j).symm.trans
      (hschedule β δ hle).2.2.2.1
  have hp : prefixDuration β δ j = 0 := by simp [prefixDuration, hj]
  simpa [globalTime, hp, hs, β.property.ne'] using clampTime_eq u

theorem Cat_one {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (hschedule : ScheduleStatement) (G : Gas N X) (β δ : Duration) (hle : δ.val ≤ β.val)
    (hJ : slabCount β δ = 1) (w : Decomposed N X β δ) (j : Fin (slabCount β δ)) :
    Cat G β δ w = w.2 j := by
  have hp : catPath G β δ w = (w.2 j).2 := by
    apply catPath_eq_of_Joins hschedule G β δ hle w
    intro k u i
    have hkj : k = j := Fin.ext (by omega)
    subst k
    rw [globalTime_one hschedule β δ hle hJ]
    have hj : j.val = 0 := by omega
    simp [hj, prefixPermutation]
  apply Prod.ext
  · apply Subtype.ext
    change (prefixPermutation w.2 (slabCount β δ) : Fin N → Fin N) = (w.2 j).1.val
    rw [prefixPermutation_one hJ w.2 j]
    rfl
  · exact hp

end SFLean.Full.W.SLW049

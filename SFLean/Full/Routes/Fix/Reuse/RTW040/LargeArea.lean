module

-- Reused proof work from RTW040.
public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW040
open SFLean.Full.Routes

theorem area_le_sqrt_max_mul_length {a M l : ℝ} (hl : 0 ≤ l)
    (haM : a ≤ M) (ha : a ≤ l ^ 2 / 16) : a ≤ Real.sqrt M * l / 4 := by
  by_cases hapos : 0 < a
  · have hsM : Real.sqrt a ≤ Real.sqrt M := Real.sqrt_le_sqrt haM
    have hsl : Real.sqrt a ≤ l / 4 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc
      a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt hapos.le).symm
      _ ≤ Real.sqrt M * (l / 4) :=
        mul_le_mul hsM hsl (Real.sqrt_nonneg a) (Real.sqrt_nonneg M)
      _ = Real.sqrt M * l / 4 := by ring
  · exact (le_of_not_gt hapos).trans (by positivity)

theorem positive_sum_has_positive_member {α : Type*} (L : List α) (f : α → ℝ)
    (h : 0 < (L.map f).sum) : ∃ c ∈ L, 0 < f c := by
  by_contra hn
  have hnonpos : ∀ c ∈ L, f c ≤ 0 := by
    intro c hc
    exact le_of_not_gt (fun hp => hn ⟨c, hc, hp⟩)
  have hsum : (L.map f).sum ≤ 0 := by
    calc
      (L.map f).sum ≤ (L.map fun _ => (0 : ℝ)).sum := List.sum_le_sum hnonpos
      _ = 0 := by simp
  exact (not_le_of_gt h) hsum

theorem large_area_cycle_of_decomposition (P : List Vertex)
    (harea : area P = ((cycles P).map area).sum)
    (hlength : ((cycles P).map List.length).sum = P.length)
    (hiso : ∀ c ∈ cycles P, area c ≤ (c.length : ℝ) ^ 2 / 16)
    (hpos : 0 < area P) :
    ∃ c ∈ cycles P, 16 * area P ^ 2 / (P.length : ℝ) ^ 2 ≤ area c := by
  obtain ⟨d, hd, hdpos⟩ := positive_sum_has_positive_member (cycles P) area
    (by rwa [← harea])
  obtain ⟨c, hc, hmax⟩ := (cycles P).toFinset.exists_max_image area
    ⟨d, List.mem_toFinset.mpr hd⟩
  have hc' : c ∈ cycles P := List.mem_toFinset.mp hc
  have hcpos : 0 < area c := hdpos.trans_le (hmax d (List.mem_toFinset.mpr hd))
  have hpoint : ∀ e ∈ cycles P,
      area e ≤ Real.sqrt (area c) * (e.length : ℝ) / 4 := by
    intro e he
    exact area_le_sqrt_max_mul_length (by positivity)
      (hmax e (List.mem_toFinset.mpr he)) (hiso e he)
  have hbound : area P ≤ Real.sqrt (area c) * (P.length : ℝ) / 4 := by
    rw [harea]
    calc
      ((cycles P).map area).sum ≤
          ((cycles P).map fun e => Real.sqrt (area c) * (e.length : ℝ) / 4).sum :=
        List.sum_le_sum hpoint
      _ = Real.sqrt (area c) * (P.length : ℝ) / 4 := by
        have hcast : (((cycles P).map fun e => (e.length : ℝ)).sum) =
            (P.length : ℝ) := by
          rw [← hlength, Nat.cast_list_sum, List.map_map]
          rfl
        simp_rw [div_eq_mul_inv, mul_right_comm (Real.sqrt (area c))]
        rw [List.sum_map_mul_left, hcast]
  have hlengthpos : 0 < (P.length : ℝ) := by
    by_contra hn
    have hz : (P.length : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (by positivity)
    rw [hz, mul_zero, zero_div] at hbound
    exact (not_le_of_gt hpos) hbound
  refine ⟨c, hc', (div_le_iff₀ (sq_pos_of_pos hlengthpos)).mpr ?_⟩
  have hsquare := mul_self_le_mul_self hpos.le hbound
  have hroot := Real.sq_sqrt hcpos.le
  nlinarith

theorem largeAreaCycle_from_geometry (hiso : AreaIsoperimetricStatement)
    (hfun : CycleFunctionalsStatement) (hpart : CycleStepPartitionStatement) :
    LargeAreaCycleStatement := by
  intro P hclosed hpos
  obtain ⟨_, hcycles, hlength⟩ := hpart 0 P (Or.inl rfl) hclosed
  apply large_area_cycle_of_decomposition P (hfun.2.1 P hclosed) hlength
  · intro c hc
    exact (le_abs_self (area c)).trans (hiso c (hcycles c hc).1)
  · exact hpos

end SFLean.Full.Routes.Fix.Reuse.RTW040

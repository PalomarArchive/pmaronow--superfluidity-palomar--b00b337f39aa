module

public import SFLean.Full.Torus.MassNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SFLean.Full.W.LTX067

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem lift_difference (p : SlabParams) (ω : RowPath p) (z : C(Time, R3))
    (hz : isLift (side p) ω z) (s t : Time) :
    lift p ω s - lift p ω t = z s - z t := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hl : isLift (side p) ω (lift p ω) := Classical.epsilon_spec ⟨z, hz⟩
  ext c
  have hc (u : Time) : ((lift p ω u c - z u c : ℝ) : AddCircle (side p).val) = 0 := by
    rw [AddCircle.coe_sub, hl u c, hz u c, sub_self]
  have he := (AddCircle.isCoveringMap_coe (side p).val).const_of_comp
    (show Continuous (fun u : Time => lift p ω u c - z u c) by fun_prop)
    (fun u v => (hc u).trans (hc v).symm) s t
  change lift p ω s c - lift p ω t c = z s c - z t c
  linarith

theorem diameter_nonneg (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    0 ≤ diameterOn p ω A := by
  apply Real.sSup_nonneg
  rintro d ⟨s, hs, t, ht, rfl⟩
  exact norm_nonneg _

theorem radius_pos (p : SlabParams) (hs : standing p) : 0 < r p := by
  have hα : 0 < p.α := by linarith [hs.1.1, hs.2.2.2.2.1.1]
  have hD : 0 < D p := by linarith [hs.2.2.2.1]
  exact div_pos hα hD

theorem oscillation_nonneg (p : SlabParams) (hs : standing p) (ω : RowPath p) (k : ℕ) :
    0 ≤ oscillation p ω k :=
  div_nonneg (diameter_nonneg p ω _) (radius_pos p hs).le

theorem regular_to_half : RegularToHalfStatement := by
  intro p hs v ω hreg hconf
  obtain ⟨z, hz, hconf⟩ := hconf
  have hnorm (s t : Time) : ‖lift p ω s - lift p ω t‖ ≤ 20 := by
    rw [lift_difference p ω z hz s t]
    calc
      _ = ‖(z s - cellCenter p v) - (z t - cellCenter p v)‖ := by congr 1; abel
      _ ≤ ‖z s - cellCenter p v‖ + ‖z t - cellCenter p v‖ := norm_sub_le _ _
      _ ≤ 20 := by linarith [hconf s, hconf t]
  have hm : 0 < mt p := Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos (radius_pos p hs)))
  have hmr : (0 : ℝ) < mt p := Nat.cast_pos.mpr hm
  have hfull : (∑ k ∈ Finset.range (2 * mt p), (1 + oscillation p ω k) ^ 3) ≤
      p.sc.Creg * (2 * (mt p : ℝ)) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * mt p)).mp hreg.2.1
  have hsum (A : Finset ℕ) (hA : A ⊆ Finset.range (2 * mt p)) :
      (∑ k ∈ A, (1 + oscillation p ω k) ^ 3) / mt p ≤ 2 * p.sc.Creg := by
    apply (div_le_iff₀ hmr).2
    have hsub : (∑ k ∈ A, (1 + oscillation p ω k) ^ 3) ≤
        ∑ k ∈ Finset.range (2 * mt p), (1 + oscillation p ω k) ^ 3 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hA
      intro k hk hkA
      exact pow_nonneg (by linarith [oscillation_nonneg p hs ω k]) _
    nlinarith
  constructor
  · refine ⟨rfl, fun s _ => hnorm s zeroTime, ?_, ?_, hreg.2.2.1⟩
    · intro k hk
      exact hreg.1 k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    · apply hsum
      intro k hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · refine ⟨rfl, fun s _ => hnorm s oneTime, ?_, ?_, hreg.2.2.2⟩
    · intro k hk
      exact hreg.1 k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
    · apply hsum
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2

end SFLean.Full.W.LTX067

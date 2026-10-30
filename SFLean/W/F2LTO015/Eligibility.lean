module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO015
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem lift_increment (p : SlabParams) (ω : RowPath p) (z : C(Time,R3))
    (hz : isLift (side p) ω z) (a b : Time) :
    lift p ω a - lift p ω b = z a - z b := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have h : isLift (side p) ω (lift p ω) := Classical.epsilon_spec ⟨z, hz⟩
  ext c
  have hc (t : Time) : ((lift p ω t c - z t c : ℝ) : AddCircle (side p).val) = 0 := by
    rw [AddCircle.coe_sub, h t c, hz t c, sub_self]
  have he := (AddCircle.isCoveringMap_coe (side p).val).const_of_comp
    (show Continuous (fun t : Time => lift p ω t c - z t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) a b
  change lift p ω a c - lift p ω b c = z a c - z b c
  linarith

theorem diameter_nonneg (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    0 ≤ diameterOn p ω A := by
  apply Real.sSup_nonneg
  rintro d ⟨u, hu, v, hv, rfl⟩
  exact norm_nonneg _

theorem regular_confined_half (p : SlabParams) (hp : standing p) (v : Cell p)
    (ω : RowPath p) (hreg : regular p ω) (hconf : confined p v ω) :
    halfMinus p (ω zeroTime) ω ∧ halfPlus p (ω oneTime) ω := by
  rcases hp with ⟨hb, hN, hK, hD, hα, ht, hβ, hlocal, hm, hM⟩
  have hαp : 0 < p.α := by have := hb.1; have := hα.1; linarith
  have hr : 0 < r p := div_pos hαp (by linarith)
  have hmt : 0 < mt p := Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos hr))
  have hmtR : (0 : ℝ) < mt p := by exact_mod_cast hmt
  have hterm (k : ℕ) : 0 ≤ (1 + oscillation p ω k)^3 := by
    have hd := diameter_nonneg p ω (meshWindow p k)
    have ho : 0 ≤ oscillation p ω k := div_nonneg hd hr.le
    positivity
  have havg (S : Finset ℕ) (hS : S ⊆ Finset.range (2*mt p)) :
      (∑ k ∈ S, (1+oscillation p ω k)^3) / mt p ≤ 2*p.sc.Creg := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun k _ _ => hterm k)
    have hfull := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hmtR)).mp hreg.2.1
    apply (div_le_iff₀ hmtR).mpr
    nlinarith
  obtain ⟨z, hz, hbound⟩ := hconf
  have hdisp (a b : Time) : ‖lift p ω a-lift p ω b‖ ≤ 20 := by
    rw [lift_increment p ω z hz]
    calc
      ‖z a-z b‖ = ‖(z a-cellCenter p v)-(z b-cellCenter p v)‖ := by congr 1; abel
      _ ≤ ‖z a-cellCenter p v‖ + ‖z b-cellCenter p v‖ := norm_sub_le _ _
      _ ≤ 20 := by linarith [hbound a, hbound b]
  constructor
  · refine ⟨rfl, fun a _ => hdisp a zeroTime, ?_, ?_, hreg.2.2.1⟩
    · intro k hk
      exact hreg.1 k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    · apply havg
      intro k hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · refine ⟨rfl, fun a _ => hdisp a oneTime, ?_, ?_, hreg.2.2.2⟩
    · intro k hk
      exact hreg.1 k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
    · apply havg
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2

theorem source_subset_eligible (p : SlabParams) (hp : standing p) (s : SlabSample p)
    (hs : validSample p s) (v : Cell p) : sourceRows p s v ⊆ eligibleRows p s v := by
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  obtain ⟨hminus, hplus⟩ := regular_confined_half p hp v (pathOf p s i) hi'.2.2.2.2.1
    hi'.2.2.2.2.2
  rw [(hs.2 i).1] at hminus
  rw [(hs.2 i).2] at hplus
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1, hi'.2.2.1, hi'.2.2.2.1,
    hminus, hplus⟩

theorem useful_subset_eligible (p : SlabParams) (hp : standing p) (s : SlabSample p)
    (hs : validSample p s) (v : Cell p) : usefulRowsV2 p s v ⊆ eligibleRows p s v := by
  apply Finset.Subset.trans _ (source_subset_eligible p hp s hs v)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

theorem eligible_card_le_occupancy (p : SlabParams) (s : SlabSample p)
    (hs : validSample p s) (v : Cell p) :
    (eligibleRows p s v).card ≤ occupancy p (initial p s) v := by
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change inCell p v (pathOf p s i zeroTime)
  rw [(hs.2 i).1]
  exact (Finset.mem_filter.mp hi).2.1

end SFLean.Full.W.F2LTO015

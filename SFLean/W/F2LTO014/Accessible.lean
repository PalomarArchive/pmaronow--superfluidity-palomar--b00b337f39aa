module

public import SFLean.W.F2LTO014.Bridges
public import SFLean.W.F2LTO014.Selection

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.F2LTO014
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem avoids_frozen_of_obstacleSuccess (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∈ retained p z.2) (ω : RowPath p) (hs : obstacleSuccess p z.1 i ω) :
    avoidsFrozen p (expose p z) ω := by
  intro k j η hk s
  by_cases hkr : k ∈ retained p z.2
  · simp [expose, hkr] at hk
  · have he : (z.1.2.1.val k, pathOf p z.1 k) = (j,η) := by
      simpa only [expose, if_neg hkr, Sum.inr.injEq] using hk
    have hki : k ≠ i := by
      intro h
      exact hkr (h.symm ▸ hi)
    have hη : pathOf p z.1 k = η := congrArg Prod.snd he
    rw [← hη]
    exact hs k hki s

theorem trial_halves_success (p : SlabParams) (hp : standing p)
    (hh : RegularToHalfStatement) (z : Marked p) (i : Row p)
    (hi : i ∈ retained p z.2) (v : Cell p) (x u y : R3)
    (hx : project (side p) x = z.1.1.1 i)
    (hy : project (side p) y = z.1.1.2 (z.1.2.1.val i))
    (bc : C(Time,R3) × C(Time,R3)) (hbc : bc ∈ pinnedPairs x u y)
    (hs : trialSuccess p z.1 v i (joined p bc)) :
    minusSuccess p (expose p z) i (minusExtension p bc.1) ∧
    plusSuccess p (expose p z) (z.1.2.1.val i) (plusExtension p bc.2) := by
  have hjoin : bc.1 oneTime = bc.2 zeroTime := hbc.2.1.trans hbc.2.2.1.symm
  have hm (s : Time) (hs : s.val ≤ 1/2) :
      joined p bc s = minusExtension p bc.1 s :=
    congrArg (project (side p)) (joinedLift_minus _ _ s hs)
  have hp' (s : Time) (hs : 1/2 ≤ s.val) :
      joined p bc s = plusExtension p bc.2 s :=
    congrArg (project (side p)) (joinedLift_plus _ _ hjoin s hs)
  have hstart : joined p bc zeroTime = z.1.1.1 i := by
    change project (side p) (joinedLift _ _ zeroTime) = _
    rw [joinedLift_zero, hbc.1]
    exact hx
  have hend : joined p bc oneTime = z.1.1.2 (z.1.2.1.val i) := by
    change project (side p) (joinedLift _ _ oneTime) = _
    rw [joinedLift_one _ _ hjoin, hbc.2.2.2]
    exact hy
  have hhalves := hh p hp v (joined p bc) hs.1.1 hs.1.2
  have hminus := halfMinus_transfer p hp _ _ _ hm hhalves.1
  have hplus := halfPlus_transfer p hp _ _ _ hp' hhalves.2
  rw [hstart] at hminus
  rw [hend] at hplus
  have hf := avoids_frozen_of_obstacleSuccess p z i hi _ hs.2
  constructor
  · refine ⟨hminus, ?_⟩
    intro k j η hk s htime
    rw [← hm s htime]
    exact hf k j η hk s
  · refine ⟨hplus, ?_⟩
    intro k j η hk s htime
    rw [← hp' s htime]
    exact hf k j η hk s

theorem useful_trial_probability_le (hh : RegularToHalfStatement)
    (p : SlabParams) (hp : standing p) (z : Marked p) (i : Row p)
    (hi : i ∈ retained p z.2) (v : Cell p)
    (hv : anchor p (expose p z) i = v) (u : R3)
    (hu : ENNReal.ofReal (0.9 : ℝ) ≤
      trialLawV2 p z.1 v i u {ω | trialSuccess p z.1 v i ω}) :
    ENNReal.ofReal (0.9 : ℝ) ≤
      pMinusV2 p (expose p z) i u * pPlusV2 p (expose p z) (z.1.2.1.val i) u := by
  let x := nearestLift p (cellCenter p v) (z.1.1.1 i)
  let y := nearestLift p (cellCenter p v) (z.1.1.2 (z.1.2.1.val i))
  let := (halfBridge_endpoints p x u).1
  let := (halfBridge_endpoints p u y).1
  let μ := (normalizedHalfBridge p x u).prod (normalizedHalfBridge p u y)
  let A : Set (C(Time,R3) × C(Time,R3)) :=
    {bc | trialSuccess p z.1 v i (joined p bc)}
  have htrial : trialLawV2 p z.1 v i u {ω | trialSuccess p z.1 v i ω} = μ A :=
    trialLaw_apply p z.1 v i u _
  rw [htrial] at hu
  have hpos : μ A ≠ 0 := ne_of_gt
    ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 0.9)).trans_le hu)
  obtain ⟨bc, hsuccess, hbc⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      (ae_restrict_of_ae (pair_endpoints p x u y))
  have hclose : ‖y-u‖ ≤ 20 := joined_endpoint_close p hp hh v x u y bc hbc hsuccess.1
  have hy : nearestLift p u (z.1.1.2 (z.1.2.1.val i)) = y := by
    rw [← nearestLift_projects p (cellCenter p v) (z.1.1.2 (z.1.2.1.val i))]
    exact nearestLift_of_close p hp u y hclose
  have hbound : μ A ≤
      (normalizedHalfBridge p x u) {b | minusSuccess p (expose p z) i (minusExtension p b)} *
      (normalizedHalfBridge p u y)
        {c | plusSuccess p (expose p z) (z.1.2.1.val i) (plusExtension p c)} := by
    have hsub : ∀ᵐ bc ∂μ, bc ∈ A →
        bc ∈ {b | minusSuccess p (expose p z) i (minusExtension p b)} ×ˢ
          {c | plusSuccess p (expose p z) (z.1.2.1.val i) (plusExtension p c)} := by
      filter_upwards [pair_endpoints p x u y] with bc hbc hsuccess
      exact trial_halves_success p hp hh z i hi v x u y
        (nearestLift_projects p _ _) (nearestLift_projects p _ _) bc hbc hsuccess
    exact (measure_mono_ae hsub).trans (Measure.prod_prod_le _ _)
  have hfinal := hu.trans hbound
  unfold pMinusV2 pPlusV2
  rw [hv]
  change ENNReal.ofReal (0.9 : ℝ) ≤
    (normalizedHalfBridge p x u) _ *
      (if ‖nearestLift p u (z.1.1.2 (z.1.2.1.val i))-u‖ ≤ 20 then
        (normalizedHalfBridge p u (nearestLift p u (z.1.1.2 (z.1.2.1.val i)))) _ else 0)
  rw [hy, if_pos hclose]
  exact hfinal

theorem UsefulAccessibleStatementV2_holds :
    SFLean.Full.Fix2.LTOR.UsefulAccessibleStatementV2 := by
  intro hh p hp z hz v i hi hu
  have hv : anchor p (expose p z) i = v := anchor_eq_source p z hz v i hi hu.1.1
  intro w hw
  rw [hv] at hw ⊢
  exact (hu.2 w hw).trans (measure_mono (fun u h =>
    useful_trial_probability_le hh p hp z i hi v hv u h))

end SFLean.Full.W.F2LTO014

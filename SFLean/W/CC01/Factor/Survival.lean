module

public import SFLean.W.LNX035.Tables
public import SFLean.W.LNX038.Invariance
public import SFLean.W.LNX042.Range
public import SFLean.W.LNX043.DistantAvoidance

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem cellDistance_comm (v u : Cell) : cellDistance v u = cellDistance u v := by
  unfold cellDistance
  congr 1
  funext c
  calc
    (v c - u c).natAbs = (-(v c - u c)).natAbs := (Int.natAbs_neg _).symm
    _ = (u c - v c).natAbs := congrArg Int.natAbs (neg_sub _ _)

/-- Exactly the retained pair tests remain after the one-row restrictions. -/
theorem survival_reconstruct_iff_pairCheck (p : Parameters) (hs : standing p)
    (w : Marked p) (hw : selected p w) (π : Equiv.Perm (Row p))
    (hπ : matchesFrozen p (expose p w) π) (ω : Row p → Path)
    (hr : ∀ i ∈ rows p (expose p w), ω i ∈ permitted p (expose p w) i (π i))
    (hf : ∀ i ∉ rows p (expose p w), ω i = frozenPath p (expose p w) i) :
    joinRows p ω ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω ↔
      pairCheck p (expose p w) ω := by
  have ht := (SFLean.Full.W.LNX035.TablesStatement_holds p hs (expose p w) ⟨w,hw,rfl⟩).1
  have hfr (i : Row p) (hi : i ∉ rows p (expose p w)) : ω i = pathOf p w.1 i :=
    (hf i hi).trans (SFLean.Full.W.LNX038.frozenPath_expose p w i hi)
  constructor
  · intro hv i hi k hk hik _ s
    change r p < ‖ω i s - ω k s‖
    exact (hv s).2 i k (ne_of_lt hik)
  · intro hcheck s
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hi : i ∈ rows p (expose p w)
      · exact (SFLean.Full.W.LNX042.RetainedRangeStatement_holds p hs (expose p w) ht i hi
          (π i) (SFLean.Full.W.LNX038.matchesFrozen_maps_rows p w π hπ i hi)
          (ω i) (hr i hi) s).2
      · change ω i s ∈ _
        rw [hfr i hi]
        exact (hw.1 s).1 i
    · intro i k hik
      change r p < ‖ω i s - ω k s‖
      rw [← dist_eq_norm]
      by_cases hi : i ∈ rows p (expose p w)
      · by_cases hk : k ∈ rows p (expose p w)
        · by_cases hnear : cellDistance (anchor p (expose p w) i) (anchor p (expose p w) k) ≤ 123
          · rcases lt_or_gt_of_ne hik with hlt | hgt
            · exact hcheck i hi k hk hlt hnear s
            · rw [dist_comm]
              apply hcheck k hk i hi hgt
              rw [cellDistance_comm]
              exact hnear
          · exact SFLean.Full.W.LNX043.DistantAvoidanceStatement_holds p hs (expose p w) ht
              i hi k hk (lt_of_not_ge hnear) (π i)
              (SFLean.Full.W.LNX038.matchesFrozen_maps_rows p w π hπ i hi) (π k)
              (SFLean.Full.W.LNX038.matchesFrozen_maps_rows p w π hπ k hk)
              (ω i) (hr i hi) (ω k) (hr k hk) s
        · rw [hfr k hk]
          exact (hr i hi).2.2 k _ _ (SFLean.Full.W.LNX038.frozen_expose p w k hk) s
      · by_cases hk : k ∈ rows p (expose p w)
        · rw [dist_comm, hfr i hi]
          exact (hr k hk).2.2 i _ _ (SFLean.Full.W.LNX038.frozen_expose p w i hi) s
        · rw [hfr i hi, hfr k hk, dist_eq_norm]
          exact (hw.1 s).2 i k hik

/-- Endpoint and allocation conditions add no further restriction on a permitted fiber. -/
theorem selected_reconstruct_iff_pairCheck (p : Parameters) (hs : standing p)
    (w : Marked p) (hw : selected p w) (π : Equiv.Perm (Row p))
    (hπ : matchesFrozen p (expose p w) π) (ω : Row p → Path)
    (hr : ∀ i ∈ rows p (expose p w), ω i ∈ permitted p (expose p w) i (π i))
    (hf : ∀ i ∉ rows p (expose p w), ω i = frozenPath p (expose p w) i) :
    selected p (reconstruct p (expose p w) π ω) ↔ pairCheck p (expose p w) ω := by
  constructor
  · intro hz
    exact (survival_reconstruct_iff_pairCheck p hs w hw π hπ ω hr hf).1 hz.1
  · intro hc
    refine ⟨(survival_reconstruct_iff_pairCheck p hs w hw π hπ ω hr hf).2 hc, ?_, ?_⟩
    · intro i
      change ω i 0 = w.1.1.1 i ∧ ω i 1 = w.1.1.2 (π i)
      by_cases hi : i ∈ rows p (expose p w)
      · exact ⟨(hr i hi).1.1, (hr i hi).2.1.1⟩
      · have he := (hf i hi).trans (SFLean.Full.W.LNX038.frozenPath_expose p w i hi)
        rw [he, (SFLean.Full.W.LNX038.matchesFrozen_expose_iff p w π).1 hπ i hi]
        exact hw.2.1 i
    · intro v
      rw [SFLean.Full.W.LNX038.allocation_invariance p w hw π hπ ω hr hf v]
      exact hw.2.2 v

end SFLean.Full.W.CC01.Factor

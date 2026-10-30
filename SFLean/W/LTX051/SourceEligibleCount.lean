module

public import SFLean.W.LTX051.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SFLean.Full.W.LTX051
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def closeRows (p : SlabParams) (X : Configuration p.N (side p)) (v : Cell p) :
    Finset (Row p) :=
  Finset.univ.filter (fun i =>
    torusDistance (side p) (X i) (project (side p) (cellCenter p v)) ≤ 5 ∧
    ∃ j, j ≠ i ∧ torusDistance (side p) (X i) (X j) ≤ s0 p)

def longRows (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (Row p) :=
  (visitors p s v).filter (fun i => 1 < diameterOn p (pathOf p s i) univ)

theorem start_visits (p : SlabParams) (s : SlabSample p) (hv : validSample p s)
    (v : Cell p) (i : Row p) (hi : inCell p v (s.1.1 i)) : i ∈ visitors p s v := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, zeroTime, ?_⟩
  rw [(hv.2 i).1]
  exact (cell_distance_le_one p v _ hi).trans (by norm_num)

theorem separated_of_not_close (p : SlabParams) (X : Configuration p.N (side p))
    (v : Cell p) (i : Row p)
    (hi : torusDistance (side p) (X i) (project (side p) (cellCenter p v)) ≤ 5)
    (hnot : i ∉ closeRows p X v) :
    ∀ k, k ≠ i → s0 p < torusDistance (side p) (X i) (X k) := by
  intro k hki
  apply lt_of_not_ge
  intro h
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, k, hki, h⟩)

theorem source_of_not_discarded (p : SlabParams) (s : SlabSample p)
    (hv : validSample p s) (H : ℝ) (v : Cell p) (hc : certificate p H v s)
    (i : Row p) (hi : inCell p v (s.1.1 i))
    (hY : i ∉ closeRows p (initial p s) v)
    (hZ : i ∉ closeRows p (terminal p s) v) (hT : i ∉ longRows p s v) :
    sourceEligible p s v i := by
  have hvisit := start_visits p s hv v i hi
  have hsmall : diameterOn p (pathOf p s i) univ ≤ 1 := by
    apply le_of_not_gt
    intro h
    exact hT (Finset.mem_filter.mpr ⟨hvisit, h⟩)
  have hlocal := short_path_local p v (pathOf p s i)
    (by rw [(hv.2 i).1]; exact hi) hsmall
  have hYloc : torusDistance (side p) (initial p s i)
      (project (side p) (cellCenter p v)) ≤ 5 := by
    change torusDistance (side p) (pathOf p s i zeroTime) _ ≤ 5
    rw [(hv.2 i).1]
    exact (cell_distance_le_one p v _ hi).trans (by norm_num)
  have hsepY := separated_of_not_close p (initial p s) v i hYloc hY
  have hsepZ := separated_of_not_close p (terminal p s) v i
    ((hlocal.2 oneTime).trans (by norm_num)) hZ
  refine ⟨hi, ?_, ?_, ?_, hc.2.2.2.2.1 i hvisit, hlocal.1⟩
  · rw [← (hv.2 i).2]
    exact (hlocal.2 oneTime).trans (by norm_num)
  · intro k hki
    have h := hsepY k hki
    change s0 p < torusDistance (side p) (pathOf p s i zeroTime)
      (pathOf p s k zeroTime) at h
    simpa only [(hv.2 i).1, (hv.2 k).1] using h
  · intro l hli
    obtain ⟨k, rfl⟩ := s.2.1.property.2 l
    have hki : k ≠ i := fun h => hli (congrArg s.2.1.val h)
    have h := hsepZ k hki
    change s0 p < torusDistance (side p) (pathOf p s i oneTime)
      (pathOf p s k oneTime) at h
    simpa only [(hv.2 i).2, (hv.2 k).2] using h

theorem source_rows_subset (hh : RegularToHalfStatement) (p : SlabParams)
    (hs : standing p) (s : SlabSample p) (hv : validSample p s) (v : Cell p) :
    sourceRows p s v ⊆ eligibleRows p s v := by
  intro i hi
  rcases (Finset.mem_filter.mp hi).2 with ⟨hcell, hterm, hY, hZ, hreg, hconf⟩
  have hhalf := hh p hs v (pathOf p s i) hreg hconf
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hcell, hY, hZ, ?_, ?_⟩
  · simpa only [(hv.2 i).1] using hhalf.1
  · simpa only [(hv.2 i).2] using hhalf.2

theorem eligible_count_upper (p : SlabParams) (s : SlabSample p) (hv : validSample p s)
    (H : ℝ) (v : Cell p) (hc : certificate p H v s) :
    ((eligibleRows p s v).card : ℝ) ≤ H*D p := by
  have hsub : eligibleRows p s v ⊆ visitors p s v := by
    intro i hi
    exact start_visits p s hv v i (Finset.mem_filter.mp hi).2.1
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hc.2.2.2.1

theorem source_count_lower (p : SlabParams) (hs : standing p) (s : SlabSample p)
    (hv : validSample p s) (H : ℝ) (v : Cell p) (hc : certificate p H v s) :
    p.sc.ℓ*D p/2 ≤ ((sourceRows p s v).card : ℝ) := by
  let E := sourceRows p s v
  let A := closeRows p (initial p s) v
  let B := closeRows p (terminal p s) v
  let T := longRows p s v
  let S := Finset.univ.filter (fun i => inCell p v (initial p s i))
  have hsub : S ⊆ ((E ∪ A) ∪ B) ∪ T := by
    intro i hi
    by_cases he : i ∈ E
    · simp [he]
    by_cases ha : i ∈ A
    · simp [ha]
    by_cases hb : i ∈ B
    · simp [hb]
    by_cases ht : i ∈ T
    · simp [ht]
    exfalso
    apply he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, source_of_not_discarded p s hv H v hc i ?_ ha hb ht⟩
    have hi' := (Finset.mem_filter.mp hi).2
    change inCell p v (pathOf p s i zeroTime) at hi'
    simpa only [(hv.2 i).1] using hi'
  have hcard : S.card ≤ E.card+A.card+B.card+T.card := by
    apply (Finset.card_le_card hsub).trans
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have hcard' : (occupancy p (initial p s) v : ℝ) ≤
      (E.card : ℝ)+(A.card : ℝ)+(B.card : ℝ)+(T.card : ℝ) := by
    exact_mod_cast hcard
  have hlow := hc.1
  have hY := hc.2.1
  have hZ := hc.2.2.1
  have hT := hc.2.2.2.2.2
  change (A.card : ℝ) < p.sc.θ0*D p at hY
  change (B.card : ℝ) < p.sc.θ0*D p at hZ
  change (T.card : ℝ) < p.sc.θ0*D p at hT
  have hD : 0 < D p := lt_trans (by norm_num : (0:ℝ) < 2) hs.2.2.2.1
  have hθ := mul_le_mul_of_nonneg_right hs.1.2.2.2.1.le hD.le
  change p.sc.ℓ*D p/2 ≤ (E.card : ℝ)
  nlinarith

theorem SourceEligibleCountStatement_holds :
    SFLean.Full.Torus.SourceEligibleCountStatement := by
  intro hh p hs H hH s hv v hc
  exact ⟨source_count_lower p hs s hv H v hc,
    source_rows_subset hh p hs s hv v, eligible_count_upper p s hv H v hc⟩

end SFLean.Full.W.LTX051

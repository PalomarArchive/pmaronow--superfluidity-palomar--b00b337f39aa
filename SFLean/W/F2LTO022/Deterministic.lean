module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO022
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- The threshold in the vulnerable-cell test stays strictly below half the mean. -/
theorem threshold_bounds (x : ℝ) (hx : 16 ≤ x) :
    4 ≤ ⌊x / 4⌋₊ ∧ (⌊x / 4⌋₊ : ℝ) + 2 < x / 2 ∧
      x / 8 ≤ (⌊x / 4⌋₊ : ℝ) := by
  have hfloor := Nat.floor_le (show 0 ≤ x / 4 by linarith)
  have hlt := Nat.lt_floor_add_one (x / 4)
  refine ⟨Nat.le_floor (by linarith), ?_, ?_⟩ <;> linarith

/-- Every label used by a group is retained. -/
theorem groupRows_subset_retained (p : SlabParams) (L : Allocation p) (a : ℕ)
    (v : Cell p) : groupRows p L a v ⊆ retained p L := by
  intro i hi
  apply Finset.mem_biUnion.mpr
  refine ⟨v, Finset.mem_univ _, ?_⟩
  simp only [groupRows, List.mem_toFinset] at hi
  simp only [List.mem_toFinset]
  exact List.mem_of_mem_drop (List.mem_of_mem_take hi)

/-- The arithmetic estimates for the threshold used by every group. -/
theorem mstar_bounds (p : SlabParams) (H : ℝ) (hx : 16 ≤ qu p H * p.M) :
    4 ≤ mstar p H ∧ (mstar p H : ℝ) + 2 < qu p H * p.M / 2 ∧
      (p.M : ℝ) / mstar p H ≤ 8 / qu p H := by
  obtain ⟨hfour, hhalf, heighth⟩ := threshold_bounds (qu p H * p.M) hx
  have hq : 0 < qu p H := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Nat.cast_nonneg p.M : (0 : ℝ) ≤ p.M)
    linarith
  have hstar : (0 : ℝ) < mstar p H := by
    have hfour' : 4 ≤ mstar p H := hfour
    exact_mod_cast (show 0 < mstar p H by omega)
  refine ⟨hfour, hhalf, (div_le_div_iff₀ hstar hq).mpr ?_⟩
  change qu p H * p.M / 8 ≤ (mstar p H : ℝ) at heighth
  nlinarith

/-- Counting useful sampled rows gives a lower bound for the accessible count. -/
theorem usefulCount_le_accessibleCount
    (ha : UsefulAccessibleStatementV2) (hh : RegularToHalfStatement)
    (p : SlabParams) (hp : standing p) (z : Marked p) (hz : selected p z)
    (a : ℕ) (v : Cell p) :
    usefulCountV2 p z.1 z.2 a v ≤ accessibleCountV2 p z a v := by
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_inter.mp hi with ⟨hgroup, huse⟩
  apply Finset.mem_filter.mpr
  refine ⟨hgroup, ?_⟩
  exact ha hh p hp z hz v i (groupRows_subset_retained p z.2 a v hgroup)
    (Finset.mem_filter.mp huse).2

/-- A vulnerable certified cell must have too few useful rows in its group. -/
theorem vulnerable_domination : VulnerableDominationStatementV2 := by
  intro ha hh p hp H _ _ hsize z hz a _ v hv
  by_cases hc : certificate p H v z.1
  · right
    have hcount := usefulCount_le_accessibleCount ha hh p hp z hz a v
    have hv' : accessibleCountV2 p z a v < mstar p H + 2 :=
      (Finset.mem_filter.mp hv).2
    have hvreal : (accessibleCountV2 p z a v : ℝ) < (mstar p H : ℝ) + 2 := by
      exact_mod_cast hv'
    have hcountreal : (usefulCountV2 p z.1 z.2 a v : ℝ) ≤ accessibleCountV2 p z a v := by
      exact_mod_cast hcount
    exact lt_of_le_of_lt hcountreal (hvreal.trans (mstar_bounds p H hsize).2.1)
  · exact Or.inl hc

/-- There is at least one admissible ordered list, including the empty-list case. -/
theorem listChoices_nonempty (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    (listChoices p s v).Nonempty := by
  unfold listChoices
  split_ifs
  · have hmem : (eligibleRows p s v).toList ∈ (eligibleRows p s v).toList.permutations :=
      List.mem_permutations.mpr (List.Perm.refl _)
    exact ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
  · exact Finset.singleton_nonempty _

/-- The explicit normalized counting law of lists is a probability measure. -/
theorem listLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  constructor
  have hc : (listChoices p s v).card ≠ 0 := (listChoices_nonempty p s v).card_pos.ne'
  simp [listLaw, Measure.smul_apply, Measure.finsetSum_apply]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hc) (by simp)

/-- The source test gives slab eligibility using the half-path conversion. -/
theorem sourceRows_subset_eligible (hh : RegularToHalfStatement)
    (p : SlabParams) (hp : standing p) (s : SlabSample p) (hs : validSample p s)
    (v : Cell p) : sourceRows p s v ⊆ eligibleRows p s v := by
  intro i hi
  obtain ⟨hcell, _, hminus, hplus, hreg, hconf⟩ := (Finset.mem_filter.mp hi).2
  have hhalf := hh p hp v (pathOf p s i) hreg hconf
  rw [(hs.2 i).1, (hs.2 i).2] at hhalf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcell, hminus, hplus, hhalf⟩

/-- Every useful label is one of the source labels. -/
theorem usefulRows_subset_source (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    usefulRowsV2 p s v ⊆ sourceRows p s v := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

/-- Eligible rows start in the indicated cell of the actual initial configuration. -/
theorem eligibleRows_card_le_occupancy (p : SlabParams) (s : SlabSample p)
    (hs : validSample p s) (v : Cell p) :
    (eligibleRows p s v).card ≤ occupancy p (initial p s) v := by
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change inCell p v (pathOf p s i zeroTime)
  rw [(hs.2 i).1]
  exact (Finset.mem_filter.mp hi).2.1

/-- The useful-label assumptions supply both the population budget and marked fraction. -/
theorem certified_population_bounds (hh : RegularToHalfStatement)
    (p : SlabParams) (hp : standing p) (H : ℝ) (hH : 0 < H)
    (hu : UsefulAtV2 p H) (hbudget : (p.m : ℝ) * p.M ≤ p.sc.ℓ * D p / 2)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p)
    (hc : certificate p H v s) :
    p.m * p.M ≤ (eligibleRows p s v).card ∧
      qu p H * (eligibleRows p s v).card ≤ ((usefulRowsV2 p s v).card : ℝ) ∧
      usefulRowsV2 p s v ⊆ eligibleRows p s v := by
  have hsource := sourceRows_subset_eligible hh p hp s hs v
  obtain ⟨hlower, hfraction, hupper⟩ := hu s hs v hc
  have heligible : ((sourceRows p s v).card : ℝ) ≤ (eligibleRows p s v).card := by
    exact_mod_cast Finset.card_le_card hsource
  have hoccupied : ((eligibleRows p s v).card : ℝ) ≤ occupancy p (initial p s) v := by
    exact_mod_cast eligibleRows_card_le_occupancy p s hs v
  have hq : 0 ≤ qu p H := by
    unfold qu
    exact div_nonneg (mul_nonneg (by norm_num) hp.1.2.1.le) (by positivity)
  refine ⟨?_, ?_, (usefulRows_subset_source p s v).trans hsource⟩
  · have hcast : (p.m : ℝ) * p.M ≤ (eligibleRows p s v).card :=
      hbudget.trans (hlower.trans heligible)
    exact_mod_cast hcast
  · calc
      _ ≤ qu p H * (H * D p) := mul_le_mul_of_nonneg_left (hoccupied.trans hupper) hq
      _ = (9 / 20 : ℝ) * (p.sc.ℓ * D p) := by unfold qu; field_simp
      _ ≤ (0.9 : ℝ) * (sourceRows p s v).card := by linarith
      _ ≤ _ := hfraction

end SFLean.Full.W.F2LTO022

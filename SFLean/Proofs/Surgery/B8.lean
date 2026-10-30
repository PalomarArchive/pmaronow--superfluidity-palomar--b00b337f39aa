module

public import SFLean.Proofs.Surgery.B8_Geometry
public import SFLean.Proofs.Surgery.B8_Blocks

@[expose] public section

/-! Lemma 7.8, Steps 1–2: local opponent count, masses, and near/far comparison. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]
variable (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
variable (p : ComparisonData)

lemma b8_four_masses (hsec : SectorsCombinatorialStatement G D) :
    FourMassesStatement G D F p := by
  intro hsys hp hh hb a b u v σ ω hsrc hω
  constructor
  · intro τ hτ i hi
    have hc := b8_four_crossed hsec hsys.1 u v σ τ hsrc hτ hi
    have hperm : F.PermittedOn τ (u.selected ∪ v.selected)ᶜ ω := by
      intro k hk
      rw [b8_four_matching_eq_outside u v σ τ hτ (mem_compl.1 hk)]
      exact hω k hk
    have hlo := hh.2.2.1 τ i hc (u.selected ∪ v.selected)ᶜ
      (by simpa only [mem_compl, not_not] using hi) ω hperm
    have hm := hh.2.1 i (τ i) hc
    change _ ≤ _ at hlo
    have hz : F.zhat τ (u.selected ∪ v.selected)ᶜ ω i =
        F.K i (τ i) {x | ∀ k ∈ (u.selected ∪ v.selected)ᶜ, (x,ω k) ∈ F.ok i k} := by
      simp [Fiber.zhat, Fiber.absorbed]
    rw [hz]
    constructor
    · apply le_trans ?_ hlo
      gcongr
      exact hm.1
    · exact (measure_mono (Set.subset_univ _)).trans hm.2
  · intro i hi
    exact b8_neighbor_count hsys.1 hb u v hi

lemma b8_near_far_sandwich (hgeo : NearFarGeometryStatement G D)
    (hsec : SectorsCombinatorialStatement G D)
    (hins : LemSurgeryInsertionPart1Statement G D F p.ηglob)
    (hloc : LemSurgeryInsertionPart2Statement G D F p) :
    NearFarSandwichStatement G D F p := by
  intro hsys hp hh hcomp hball a b u v σ hsrc τ hτ ω hω
  dsimp only
  let O := (u.selected ∪ v.selected)ᶜ
  let C := nearRows D p.R u v
  let T := farRows D p.R u v
  let X := v.selected \ u.selected
  have hτfour : τ ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹,
      ract σ (u.perm⁻¹ * v.perm⁻¹)} : Finset (I ≃ J)) := by
    simp only [mem_insert, mem_singleton] at hτ ⊢
    tauto
  have hperm : F.PermittedOn τ u.selectedᶜ ω := by
    intro k hk
    have heq : τ k = σ k := by
      simp only [mem_insert, mem_singleton] at hτ
      rcases hτ with rfl | rfl
      · rfl
      · change σ (u.perm⁻¹ k) = σ k
        rw [b8_inv_fixed_outside u (mem_compl.1 hk)]
    rw [heq]
    exact hω k hk
  have hO : O ⊆ u.selectedᶜ := by
    intro k hk
    exact mem_compl.2 fun hkS => (mem_compl.1 hk) (mem_union_left _ hkS)
  have hX : X ⊆ u.selectedᶜ := by intro k hk; exact mem_compl.2 (mem_sdiff.1 hk).2
  have hT : T ⊆ u.selected := sdiff_subset
  have hC : C ⊆ u.selected := filter_subset _ _
  have hdiff : u.selected \ T = C := by
    dsimp [T, farRows, C]
    exact Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have hOX : O ∪ X = u.selectedᶜ := by
    ext k
    simp [O, X]
    tauto
  have hsetup (W₀ : Finset I) (hW₀ : W₀ ⊆ u.selected) :
      InsertionSetup F τ O u.selected X W₀ ω := by
    refine ⟨?_, ?_, ?_, hW₀, ?_, ?_⟩
    · exact disjoint_left.2 fun k hkO hk => (mem_compl.1 (hO hkO)) hk
    · exact disjoint_left.2 fun k hkO hkX =>
        (mem_compl.1 hkO) (mem_union_right _ (mem_sdiff.1 hkX).1)
    · exact disjoint_left.2 fun k hk hkX => (mem_sdiff.1 hkX).2 hk
    · exact fun k hk => hperm k (hO hk)
    · exact fun k hk => hperm k (hX hk)
  have hcross : ∀ i ∈ u.selected, crossed G D i (τ i) := by
    intro i hi
    exact b8_four_crossed hsec hsys.1 u v σ τ hsrc hτfour (mem_union_left _ hi)
  have hR : 1 ≤ p.R := (le_max_right _ _).trans hcomp.1
  have hRR : p.Rint ≤ p.R := (le_max_left _ _).trans hcomp.1
  have hdist := (hgeo hsys.1 p.R hR a b u v).2.2.2.2.1
  have hchecks : ∀ i ∈ T, ∀ k ∈ X, F.ok i k = Set.univ := by
    intro i hi k hk
    have hd := hdist i hi k (mem_sdiff.1 hk).1
    have hne : i ≠ k := by
      intro heq
      subst k
      rw [hsys.1.1] at hd
      omega
    exact hh.1 i k hne (hRR.trans_lt hd)
  have hdrop := b8_zblock_drop_opponents F τ O T X ω hchecks
  have hfarsetup : InsertionSetup F τ O T ∅ ∅ ω := by
    refine ⟨?_, by simp, by simp, empty_subset _, ?_, by simp [Fiber.PermittedOn]⟩
    · exact disjoint_left.2 fun k hkO hkT => (mem_compl.1 (hO hkO)) (hT hkT)
    · exact fun k hk => hperm k (hO hk)
  have hfar := (hins hsys hp.2.2 hh.2.2.1 τ O T ∅ ∅ ω hfarsetup).2
    (fun i hi => hcross i (hT (by simpa using hi)))
  have hbase : 0 < ((1-p.ηglob : ℝ≥0) : ℝ≥0∞) := by
    apply ENNReal.coe_pos.2
    exact tsub_pos_iff_lt.2 (hp.2.2.trans_lt (by norm_num))
  have hmass := (b8_four_masses G D F p hsec hsys hp hh hball a b u v σ ω hsrc
    (fun k hk => hω k (hO hk))).1 τ hτfour
  have hprod : 0 < ∏ i ∈ T, F.zhat τ O ω i := by
    apply pos_iff_ne_zero.2
    apply Finset.prod_ne_zero_iff.2
    intro i hi
    exact (lt_of_lt_of_le (ENNReal.mul_pos hbase.ne' (ENNReal.coe_pos.2 hp.1).ne')
      (hmass i (mem_union_left _ (hT hi))).1).ne'
  have hfarpos : 0 < F.ZBlock τ O T ∅ ω := by
    have hl := hfar.2
    simp only [sdiff_empty, b8_zblock_empty, mul_one] at hl
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.pow_pos hbase _).ne' hprod.ne') hl
  refine ⟨hfarpos, b8_zblock_lt_top F hsys.2.2.1 τ O T ∅ ω, hdrop, ?_, ?_⟩
  · let N := 2*p.Cint-1
    have hN : (N : ℝ≥0) ≤ 2*p.Cint := by
      dsimp [N]
      exact_mod_cast (Nat.sub_le (2*p.Cint) 1)
    have herr : 2*(N : ℝ≥0)*p.η1 ≤ p.ηloc := by
      calc 2*(N : ℝ≥0)*p.η1 ≤ 2*(2*p.Cint)*p.η1 := by gcongr
      _ = p.ηloc := by unfold ComparisonData.ηloc; ring
    have hbudget : ∀ i ∈ u.selected \ T,
        #{k ∈ u.selected ∪ X | k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint} ≤ N := by
      intro i hi
      have heq : u.selected ∪ X = u.selected ∪ v.selected := by
        ext k
        simp [X]
      rw [heq]
      exact b8_neighbor_count hsys.1 hball u v (mem_union_left _ (mem_sdiff.1 hi).1)
    have hl := hloc hsys hp.2.2 hh.2.2.1 hh.1 hh.2.2.2 τ O u.selected X T ω N
      (hsetup T hT) (fun i hi => hcross i (mem_sdiff.1 hi).1) hbudget
      (herr.trans (hcomp.2.trans (by norm_num)))
    rw [hdiff, hdrop, b8_zblock_eq_zs F hsys.2.2.1 τ O u.selected X hOX ω] at hl
    apply le_trans ?_ hl
    have hbase_le := ENNReal.coe_le_coe.2 (tsub_le_tsub_left herr 1)
    gcongr
  · have hu := (hins hsys hp.2.2 hh.2.2.1 τ O u.selected X T ω (hsetup T hT)).1
    rw [hdiff, hdrop, b8_zblock_eq_zs F hsys.2.2.1 τ O u.selected X hOX ω] at hu
    exact hu

/-- The frozen B8 implication, with exactly its stated dependencies. -/
theorem node_b8 : NodeB8Statement G D F p := by
  intro hgeo hsec hins hloc _
  exact ⟨b8_four_masses G D F p hsec,
    b8_near_far_sandwich G D F p hgeo hsec hins hloc⟩

end SFLean.Surgery

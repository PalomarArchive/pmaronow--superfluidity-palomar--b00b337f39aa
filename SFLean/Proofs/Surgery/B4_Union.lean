module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-!
# Lemma 7.3(2): finite union of failed checks

Source: `06-surgery.tex`, lines 132–165, at commit `edaf382`.
The fixed opponents have already been absorbed into the row measure.
-/

noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

theorem b4_measurable_checks (F : Fiber I J P) (hF : FiberLaws F)
    (i : I) (T : Finset I) (ω : I → P) :
    MeasurableSet {x | ∀ k ∈ T, (x, ω k) ∈ F.ok i k} := by
  have heq : {x | ∀ k ∈ T, (x, ω k) ∈ F.ok i k} =
      ⋂ k ∈ T, (fun x => (x, ω k)) ⁻¹' F.ok i k := by ext x; simp
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
    (measurable_id.prodMk measurable_const) (hF.2.2.2.1 i k)

/-- A finite union bounds the mass lost to the nearby opponents. -/
theorem b4_local_union (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hF : FiberLaws F)
    (h1 : H1at G D F p.Rint) (h31 : H31at G D F p.η1)
    (τ : I ≃ J) (O T : Finset I) (ω ξ : I → P) (i : I) (N : ℕ)
    (hcross : crossed G D i (τ i)) (hiT : i ∉ T)
    (hperm : F.PermittedOn τ T ξ)
    (hcount : #{k ∈ T | k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint} ≤ N)
    (hhalf : F.K i (τ i) Set.univ ≤ 2 * F.zhat τ O ω i) :
    ((1 - 2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i ≤
      F.absorbed τ O ω i {x | ∀ k ∈ T, (x, ξ k) ∈ F.ok i k} := by
  haveI : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  let ν := F.absorbed τ O ω i
  let A : Set P := {x | ∀ k ∈ T, (x, ξ k) ∈ F.ok i k}
  let V := T.filter fun k => k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint
  have hν : ν ≤ F.K i (τ i) := Measure.restrict_le_self
  have hAm : MeasurableSet A := b4_measurable_checks F hF i T ξ
  have hbad : Aᶜ ⊆ ⋃ k ∈ V, {x | (x, ξ k) ∉ F.ok i k} := by
    intro x hx
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨k, hk, hbad⟩ := hx
    have hki : k ≠ i := fun h => hiT (h ▸ hk)
    have hnear : G.dist (D.anch i) (D.anch k) ≤ p.Rint := by
      by_contra hn
      have heq := h1 i k hki.symm (lt_of_not_ge hn)
      exact hbad (by rw [heq]; trivial)
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨mem_filter.mpr ⟨hk, hki, hnear⟩, hbad⟩⟩
  have hloss : ν Aᶜ ≤ ((2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * ν Set.univ := by
    calc
      ν Aᶜ ≤ F.K i (τ i) Aᶜ := hν _
      _ ≤ F.K i (τ i) (⋃ k ∈ V, {x | (x, ξ k) ∉ F.ok i k}) := measure_mono hbad
      _ ≤ ∑ k ∈ V, F.K i (τ i) {x | (x, ξ k) ∉ F.ok i k} :=
        measure_biUnion_finset_le V _
      _ ≤ ∑ k ∈ V, (p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ := by
        apply Finset.sum_le_sum
        intro k hk
        exact h31 τ i hcross k (mem_filter.mp hk).2.1 (ξ k)
          (hperm k (mem_filter.mp hk).1)
      _ = (V.card : ℝ≥0∞) * ((p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ) := by
        simp [nsmul_eq_mul]
      _ ≤ (N : ℝ≥0∞) * ((p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ) := by
        gcongr
      _ ≤ (N : ℝ≥0∞) * ((p.η1 : ℝ≥0∞) * (2 * ν Set.univ)) := by
        gcongr
        exact hhalf
      _ = ((2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * ν Set.univ := by
        push_cast
        ring
  change ((1 - 2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * ν Set.univ ≤ ν A
  rw [ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.sub_mul (fun _ _ => (hν _).trans_lt (measure_lt_top _ _ ) |>.ne), one_mul]
  apply tsub_le_iff_right.mpr
  calc
    ν Set.univ = ν A + ν Aᶜ := (measure_add_measure_compl hAm).symm
    _ ≤ ν A + ((2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * ν Set.univ :=
      add_le_add le_rfl hloss

end SFLean.Surgery

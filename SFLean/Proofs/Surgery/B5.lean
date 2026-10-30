module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-!
# Lemma 7.6(1): target normalizers and normalized surgery action

Source: `06-surgery.tex`, Lemma 7.6(1), lines 217–234.
The three dependencies are exactly those of the frozen B5 contract.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

omit [Fintype J] [DecidableEq J] in
/-- With no absorbed rows, block checks against the complement are precisely all checks meeting S. -/
theorem b5_zblock_compl (F : Fiber I J P) (τ : I ≃ J) (S : Finset I) (ω : I → P) :
    F.ZBlock τ ∅ S Sᶜ ω = F.ZS τ S ω := by
  have hchecks : F.passBlock S Sᶜ = F.passSet S := by
    ext z
    constructor
    · intro h i hi k hki
      by_cases hk : k ∈ S
      · exact h.1 i hi k hk hki
      · exact h.2 i hi k (Finset.mem_compl.mpr hk)
    · intro h
      exact ⟨fun i hi k _ hki => h i hi k hki,
        fun i hi k hk => h i hi k (by
          intro hki
          subst k
          exact (Finset.mem_compl.mp hk) hi)⟩
  simp [Fiber.ZBlock, Fiber.absorbed, hchecks, Fiber.ZS, Fiber.Φ]

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- Integrating an empty block gives the unit mass. -/
theorem b5_zblock_empty (F : Fiber I J P) (τ : I ≃ J) (O X : Finset I) (ω : I → P) :
    F.ZBlock τ O ∅ X ω = 1 := by
  simp [Fiber.ZBlock, Fiber.passBlock]

omit [Fintype J] [DecidableEq J] in
/-- A positive selected rate forces every selected accessibility test to pass. -/
theorem b5_accessible_of_rate_pos (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (RM : RouteMap G Skel) {a : Grp} (u : LabeledRoute G D a) (σ : I ≃ J) (Γ : Skel)
    (hR : 0 < u.R RM σ Γ) : ∀ i ∈ u.selected, D.A i (σ i) = true := by
  have hr : rate u.2 σ ≠ 0 := by
    intro h
    simp [LabeledRoute.R, selRate, h] at hR
  intro i hi
  change i ∈ u.2.rows.toFinset at hi
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hi)
  by_contra hA
  apply hr
  unfold rate
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hA])

omit [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq Cell] [DecidableEq Grp] in
/-- The route permutation leaves every unselected row fixed. -/
theorem b5_ract_eq_outside (G : CellGeom Cell) (D : RowData I J Cell Grp)
    {a : Grp} (u : LabeledRoute G D a) (σ : I ≃ J) {i : I} (hi : i ∉ u.selected) :
    ract σ u.perm i = σ i := by
  change σ (u.2.rows.formPerm i) = σ i
  rw [List.formPerm_apply_of_notMem (by
    simpa only [LabeledRoute.selected, Labeling.selected, List.mem_toFinset] using hi)]

/-- Lemma 7.6(1), with precisely the frozen node's arguments and dependency implications. -/
theorem node_b5 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB5Statement G D F RM p := by
  intro hsectors hinsertion hmeasure hgood a u Γ σ ω hR hω
  obtain ⟨hsystem, hmass, hhyp, hrouter⟩ := hgood
  have hcross : ∀ i ∈ u.selected, crossed G D i (ract σ u.perm i) := by
    intro i hi
    exact ((hsectors hsystem.1).1 a u σ
      (b5_accessible_of_rate_pos G D RM u σ Γ hR) i hi).2
  have houtside : F.PermittedOn (ract σ u.perm) u.selectedᶜ ω := by
    intro i hi
    rw [b5_ract_eq_outside G D u σ (Finset.mem_compl.mp hi)]
    exact hω i (Finset.mem_univ i)
  have hsetup : InsertionSetup F (ract σ u.perm) ∅ u.selected u.selectedᶜ ∅ ω := by
    refine ⟨by simp, by simp, disjoint_compl_right, by simp, ?_, houtside⟩
    simp [Fiber.PermittedOn]
  have hlower := (hinsertion hsystem hmass.2.2 hhyp.2.2.1
    (ract σ u.perm) ∅ u.selected u.selectedᶜ ∅ ω hsetup).2 (by simpa using hcross)
  have hraw : ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ u.selected.card *
      (∏ i ∈ u.selected, F.K i (ract σ u.perm i) Set.univ) ≤
      F.ZS (ract σ u.perm) u.selected ω := by
    simpa [Fiber.zhat, Fiber.absorbed, b5_zblock_empty, b5_zblock_compl] using hlower.2
  have hbase_le : ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast (tsub_le_self : (1 - p.ηglob : ℝ≥0) ≤ 1)
  have hsquare : ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 ≤
      ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) := by
    simpa [pow_two] using mul_le_mul_left
      hbase_le ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞)
  have hprod : (∏ i ∈ u.selected,
      ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * F.K i (ract σ u.perm i) Set.univ) ≤
      F.ZS (ract σ u.perm) u.selected ω := by
    calc
      _ ≤ ∏ i ∈ u.selected,
          ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) * F.K i (ract σ u.perm i) Set.univ :=
        Finset.prod_le_prod fun i _ => mul_le_mul_left hsquare _
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ _ := hraw
  have hconstant :
      (((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * p.zlo) ^ u.selected.card ≤
      (∏ i ∈ u.selected,
        ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * F.K i (ract σ u.perm i) Set.univ) := by
    calc
      _ = ∏ _i ∈ u.selected,
          (((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * p.zlo) := by simp
      _ ≤ _ := Finset.prod_le_prod fun i hi =>
        mul_le_mul_right (hhyp.2.1 i _ (hcross i hi)).1 _
  have hbase_pos : (0 : ℝ≥0) < 1 - p.ηglob := by
    exact tsub_pos_iff_lt.mpr (lt_of_le_of_lt hmass.2.2 (by norm_num))
  have hpos : 0 < (((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) ^ 2 * p.zlo) ^ u.selected.card := by
    exact ENNReal.pow_pos (ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.pow_pos (by exact_mod_cast hbase_pos) 2, by exact_mod_cast hmass.1⟩) _
  have hfinite := (hmeasure hsystem.2.2).2.1 (ract σ u.perm) u.selected ω
  refine ⟨hprod, hconstant.trans hprod, hpos, hfinite, ?_⟩
  have hnorm_pos : 0 < F.ZS (ract σ u.perm) u.selected ω :=
    hpos.trans_le (hconstant.trans hprod)
  simp only [Fiber.qAct, mul_one]
  change u.R RM σ Γ * (F.ZS (ract σ u.perm) u.selected ω /
    F.ZS (ract σ u.perm) u.selected ω) = u.R RM σ Γ
  rw [ENNReal.div_self (ne_of_gt hnorm_pos) hfinite, mul_one]

end SFLean.Surgery

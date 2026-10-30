module

public import SFLean.Proofs.Surgery.B9_Insertion
public import SFLean.Proofs.Surgery.B9_Routes

@[expose] public section

/-! Conditional row retention under the absorbed measures. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- A small failed-check mass gives the corresponding retained-mass lower bound. -/
theorem b9_retention_of_failure {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] (η : ℝ≥0) (hη : η ≤ 1)
    (A : Set P) (hA : MeasurableSet A) (hf : μ Aᶜ ≤ (η : ℝ≥0∞) * μ Set.univ) :
    ((1-η : ℝ≥0) : ℝ≥0∞) * μ Set.univ ≤ μ A := by
  have hs : ((1-η : ℝ≥0) : ℝ≥0∞) + η = 1 := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le hη, ENNReal.coe_one]
  apply ENNReal.le_of_add_le_add_right (a := (η : ℝ≥0∞) * μ Set.univ)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ Set.univ))
  calc
    _ = μ Set.univ := by rw [← add_mul, hs, one_mul]
    _ = μ A + μ Aᶜ := (measure_add_measure_compl hA).symm
    _ ≤ μ A + (η : ℝ≥0∞) * μ Set.univ := add_le_add le_rfl hf

variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Absorption retains at least half of a crossed row's original mass. -/
theorem b9_original_mass_le_twice_absorbed (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hp : MassParameters p)
    (hH : FiberHypotheses G D F p) (τ : I ≃ J) (O : Finset I) (ω : I → P)
    (hω : F.PermittedOn τ O ω) (i : I) (hi : i ∉ O) (hc : crossed G D i (τ i)) :
    F.K i (τ i) Set.univ ≤ 2 * F.zhat τ O ω i := by
  have hm : ((1-p.ηglob : ℝ≥0) : ℝ≥0∞) * F.K i (τ i) Set.univ ≤ F.zhat τ O ω i := by
    simpa [Fiber.zhat, Fiber.absorbed] using hH.2.2.1 τ i hc O hi ω hω
  have hh : ((1/2 : ℝ≥0) : ℝ≥0∞) * F.K i (τ i) Set.univ ≤ F.zhat τ O ω i :=
    (mul_le_mul' (ENNReal.coe_le_coe.mpr (b9_half_le_gap hp.2.2)) le_rfl).trans hm
  calc
    _ = 2 * (((1/2 : ℝ≥0) : ℝ≥0∞) * F.K i (τ i) Set.univ) := by
      have he : (2 : ℝ≥0∞) * ((1/2 : ℝ≥0) : ℝ≥0∞) = 1 := by
        exact_mod_cast (show (2 : ℝ≥0)*(1/2 : ℝ≥0) = 1 by norm_num)
      rw [← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hh

/-- H1 and H31 bound the union of failed checks with the integrated opponents. -/
theorem b9_absorbed_failure_bound (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hp : MassParameters p)
    (hH : FiberHypotheses G D F p) (τ : I ≃ J) (O : Finset I) (ω : I → P)
    (hω : F.PermittedOn τ O ω) (i : I) (hiO : i ∉ O) (hc : crossed G D i (τ i))
    (W : Finset I) (hiW : i ∉ W) (z : I → P) (hz : F.PermittedOn τ W z)
    (N : ℕ) (hN : (W.filter fun k => G.dist (D.anch i) (D.anch k) ≤ p.Rint).card ≤ N)
    (hbudget : 2*(N : ℝ≥0)*p.η1 ≤ p.ηloc) :
    F.absorbed τ O ω i {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k}ᶜ ≤
      (p.ηloc : ℝ≥0∞) * F.zhat τ O ω i := by
  let V := W.filter fun k => G.dist (D.anch i) (D.anch k) ≤ p.Rint
  let bad := fun k => {x : P | (x,z k) ∉ F.ok i k}
  have hsub : {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k}ᶜ ⊆ ⋃ k ∈ V, bad k := by
    intro x hx
    have hn : ¬ ∀ k ∈ W, (x,z k) ∈ F.ok i k := hx
    push Not at hn
    obtain ⟨k,hk,hbad⟩ := hn
    have hki : k ≠ i := ne_of_mem_of_not_mem hk hiW
    have hd : G.dist (D.anch i) (D.anch k) ≤ p.Rint := by
      by_contra hn
      have he := hH.1 i k hki.symm (by omega)
      exact hbad (by rw [he]; trivial)
    exact Set.mem_iUnion_of_mem k (Set.mem_iUnion_of_mem (mem_filter.mpr ⟨hk,hd⟩) hbad)
  have hf : ∀ k ∈ V, F.absorbed τ O ω i (bad k) ≤
      (p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ := by
    intro k hk
    have hkW := (mem_filter.mp hk).1
    calc
      _ ≤ F.K i (τ i) (bad k) := Measure.restrict_apply_le _ _
      _ ≤ _ := hH.2.2.2 τ i hc k (ne_of_mem_of_not_mem hkW hiW) (z k) (hz k hkW)
  calc
    _ ≤ F.absorbed τ O ω i (⋃ k ∈ V, bad k) := measure_mono hsub
    _ ≤ ∑ k ∈ V, F.absorbed τ O ω i (bad k) := measure_biUnion_finset_le V bad
    _ ≤ ∑ k ∈ V, (p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ := Finset.sum_le_sum hf
    _ = (V.card : ℝ≥0∞) * ((p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ) := by simp
    _ ≤ (N : ℝ≥0∞) * ((p.η1 : ℝ≥0∞) * F.K i (τ i) Set.univ) := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast hN
    _ ≤ (N : ℝ≥0∞) * ((p.η1 : ℝ≥0∞) * (2 * F.zhat τ O ω i)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (b9_original_mass_le_twice_absorbed G D F p hp hH τ O ω hω i hiO hc))
    _ = ((2*(N : ℝ≥0)*p.η1 : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i := by push_cast; ring
    _ ≤ _ := mul_le_mul' (ENNReal.coe_le_coe.mpr hbudget) le_rfl

/-- The concrete conditional retention bound required by the block insertion helper. -/
theorem b9_absorbed_row_retention (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hF : FiberLaws F) (hp : MassParameters p)
    (hH : FiberHypotheses G D F p) (hComp : ComparisonParameters p)
    (τ : I ≃ J) (O : Finset I) (ω : I → P) (hω : F.PermittedOn τ O ω)
    (i : I) (hiO : i ∉ O) (hc : crossed G D i (τ i))
    (W : Finset I) (hiW : i ∉ W) (z : I → P) (hz : F.PermittedOn τ W z)
    (N : ℕ) (hN : (W.filter fun k => G.dist (D.anch i) (D.anch k) ≤ p.Rint).card ≤ N)
    (hbudget : 2*(N : ℝ≥0)*p.η1 ≤ p.ηloc) :
    ((1-p.ηloc : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i ≤
      F.absorbed τ O ω i {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k} := by
  letI : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  letI : IsFiniteMeasure (F.absorbed τ O ω i) := by unfold Fiber.absorbed; infer_instance
  have hm : MeasurableSet {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k} := by
    have he : {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k} =
        ⋂ k ∈ W, (fun x => (x,z k)) ⁻¹' F.ok i k := by ext x; simp
    rw [he]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
      (measurable_id.prodMk measurable_const) (hF.2.2.2.1 i k)
  exact b9_retention_of_failure (F.absorbed τ O ω i) p.ηloc
    (hComp.2.trans (by norm_num)) _ hm
    (b9_absorbed_failure_bound G D F p hp hH τ O ω hω i hiO hc W hiW z hz N hN hbudget)

end SFLean.Surgery

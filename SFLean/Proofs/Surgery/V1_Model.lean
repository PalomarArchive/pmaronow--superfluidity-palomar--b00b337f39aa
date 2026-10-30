module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The finite fixed-fiber witness for V1
The cells are the square in cyclic order. The named Bool law gives the rare
value true mass 1/1000. Any pair passes if at least one path is false.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.V1

def geom : CellGeom (Fin 4) where
  dist x y := if x = y then 0 else 1
  face x y := (x.val + y.val) % 2 = 1

theorem geom_laws : GeomLaws geom := by
  unfold GeomLaws geom
  decide

def rows : RowData (Fin 4 × Fin 4) (Fin 4 × Fin 4) (Fin 4) (Fin 1) where
  anch := Prod.fst
  grp _ := 0
  A _ _ := true
  Λact := univ
  mstar := 4
  M := 4

theorem cell_rows_card (a : Fin 1) (v : Fin 4) : (cellRows rows a v).card = 4 := by
  fin_cases a
  fin_cases v <;> decide

theorem count_eq (a : Fin 1) (τ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) (v : Fin 4) :
    count rows a τ v = 4 := by
  change (#{i : Fin 4 × Fin 4 | i.1 = v ∧ (0 : Fin 1) = a ∧ true = true}) = 4
  fin_cases a
  fin_cases v <;> decide

theorem bad_eq (a : Fin 1) (τ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) :
    bad rows a τ = ∅ := by
  simp only [bad, count_eq]
  decide

theorem vuln_eq (a : Fin 1) (τ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) :
    vuln rows a τ = univ := by
  simp only [vuln, count_eq]
  decide

def law : Measure Bool :=
  ((1 / 1000 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((999 / 1000 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

theorem law_univ : law Set.univ = 1 := by
  simp only [law, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have h : (1 / 1000 : ℝ≥0) + 999 / 1000 = 1 := by
    apply Subtype.ext
    norm_num
  exact_mod_cast h

theorem law_false : law {false} = ((999 / 1000 : ℝ≥0) : ℝ≥0∞) := by norm_num [law]

theorem law_true : law {true} = ((1 / 1000 : ℝ≥0) : ℝ≥0∞) := by norm_num [law]

theorem law_probability : IsProbabilityMeasure law := ⟨law_univ⟩

def fiber : Fiber (Fin 4 × Fin 4) (Fin 4 × Fin 4) Bool where
  K _ _ := law
  permitted _ _ := Set.univ
  ok _ _ := {p | p.1 = false ∨ p.2 = false}

theorem fiber_laws : FiberLaws fiber := by
  have := law_probability
  refine ⟨fun _ _ => (show IsFiniteMeasure law from inferInstance), fun _ _ => MeasurableSet.univ,
    ?_, fun _ _ => MeasurableSet.of_discrete, ?_⟩
  · intro i j
    change law (Set.univᶜ) = 0
    simp only [Set.compl_univ, measure_empty]
  · intro i k x y
    exact or_comm

theorem false_pass : (fun _ => false) ∈ fiber.passSet (univ : Finset (Fin 4 × Fin 4)) := by
  intro i hi k hk
  exact Or.inl rfl

theorem partition_pos (τ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) : 0 < fiber.Z τ := by
  have := law_probability
  have hle : (fiber.pathMeasure τ) {fun _ => false} ≤ fiber.Z τ := by
    rw [← lintegral_indicator_one (measurableSet_singleton (fun _ => false))]
    apply lintegral_mono
    intro ω
    change ({fun _ => false} : Set ((Fin 4 × Fin 4) → Bool)).indicator
      (fun _ => (1 : ℝ≥0∞)) ω ≤ fiber.Φ univ ω
    by_cases hω : ω = (fun _ => false)
    · subst ω
      simp only [Set.indicator_of_mem (Set.mem_singleton _), Fiber.Φ,
        Set.indicator_of_mem false_pass]
      exact le_rfl
    · rw [Set.indicator_of_notMem (show ω ∉ ({fun _ => false} :
        Set ((Fin 4 × Fin 4) → Bool)) from hω)]
      exact zero_le
  apply lt_of_lt_of_le _ hle
  simp only [Fiber.pathMeasure, fiber, Measure.pi_singleton]
  rw [pos_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [law_false]
  norm_num

theorem partition_le_one (τ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) : fiber.Z τ ≤ 1 := by
  have := law_probability
  calc
    fiber.Z τ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂fiber.pathMeasure τ :=
      lintegral_mono fun ω => by
        change (fiber.passSet univ).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ 1
        by_cases h : ω ∈ fiber.passSet univ <;> simp [Set.indicator, h]
    _ = 1 := by simp [Fiber.pathMeasure, fiber]

theorem fiber_base : FiberBase fiber := by
  refine ⟨fiber_laws, ?_, ?_⟩
  · exact (partition_pos (Equiv.refl _)).trans_le
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (Equiv.refl _)))
  · apply ENNReal.sum_ne_top.mpr
    intro τ hτ
    exact ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (partition_le_one τ)

def params : ComparisonData where
  Rint := 1
  Cint := 4
  R := 1
  Rc := 3
  zlo := 1
  zhi := 1
  ηglob := 1 / 1000
  η1 := 1 / 1000

theorem fiber_hypotheses : FiberHypotheses geom rows fiber params := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i k hne hdist
    have : geom.dist i.1 k.1 ≤ 1 := by
      change (if i.1 = k.1 then 0 else 1) ≤ 1
      split <;> omega
    exact False.elim (Nat.not_lt_of_ge this hdist)
  · intro i j hij
    change (1 : ℝ≥0∞) ≤ law Set.univ ∧ law Set.univ ≤ 1
    rw [law_univ]
    exact ⟨le_rfl, le_rfl⟩
  · intro τ i hi T hiT ω hω
    have hsub : ({false} : Set Bool) ⊆ {x | ∀ k ∈ T, (x, ω k) ∈ fiber.ok i k} := by
      intro x hx
      have hx' : x = false := hx
      intro k hk
      exact Or.inl hx'
    have hm := measure_mono (μ := law) hsub
    rw [law_false] at hm
    change ((1 - (1/1000) : ℝ≥0) : ℝ≥0∞) * law Set.univ ≤ _
    rw [law_univ, mul_one]
    have he : (1 - (1/1000) : ℝ≥0) = 999/1000 := by
      apply Subtype.ext
      norm_num [NNReal.sub_def]
    rw [he]
    exact hm
  · intro τ i hi k hki x hx
    have hsub : {y | (y, x) ∉ fiber.ok i k} ⊆ ({true} : Set Bool) := by
      intro y hy
      cases y
      · exact False.elim (hy (Or.inl rfl))
      · exact rfl
    have hm := measure_mono (μ := law) hsub
    rw [law_true] at hm
    change law _ ≤ ((1/1000 : ℝ≥0) : ℝ≥0∞) * law Set.univ
    rw [law_univ, mul_one]
    exact hm

theorem mass_parameters : MassParameters params := by
  refine ⟨by norm_num [params], le_rfl, ?_⟩
  change (1/1000 : ℝ≥0) ≤ 1/2
  rw [← NNReal.coe_le_coe]
  norm_num

theorem comparison_parameters : ComparisonParameters params := by
  refine ⟨by decide, ?_⟩
  change (4 * 4 * (1/1000) : ℝ≥0) ≤ 1/2
  rw [← NNReal.coe_le_coe]
  norm_num

theorem ball_bound : BallBound geom params.Rint params.Cint := by
  intro x s hs
  exact (Finset.card_le_univ s).trans_eq (by decide)

end SFLean.Surgery.V1

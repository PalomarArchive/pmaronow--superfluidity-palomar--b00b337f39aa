module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

/-!
# One conull set of normalized fibre densities

Source: Aronow–Lopatto, `04-variance.tex:110–113`, Lemma 5.4 (`lem:var-fibers`).
The proof uses a countable generating pi-system of finite intersections and the
rectangle identity supplied by N7a.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Finite intersections of a generating sequence form a countable generating pi-system. -/
lemma exists_countable_fiber_pi_system [MeasurableSpace.CountablyGenerated X] :
    ∃ C : Set (Set X), C.Countable ∧ IsPiSystem C ∧ Set.univ ∈ C ∧
      ‹MeasurableSpace X› = MeasurableSpace.generateFrom C ∧
      ∀ B ∈ C, MeasurableSet B := by
  classical
  let g := MeasurableSpace.natGeneratingSequence X
  let f : Finset ℕ → Set X := fun F => ⋂ n ∈ F, g n
  let C : Set (Set X) := Set.range f
  have hm : ∀ F, MeasurableSet (f F) := by
    intro F
    exact MeasurableSet.biInter F.countable_toSet
      (fun n _ => MeasurableSpace.measurableSet_natGeneratingSequence n)
  refine ⟨C, Set.countable_range _, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨F, rfl⟩ B ⟨G, rfl⟩ _
    refine ⟨F ∪ G, ?_⟩
    ext x
    simp [f, or_imp, forall_and]
  · exact ⟨∅, by simp [f]⟩
  · apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence X]
      apply MeasurableSpace.generateFrom_mono
      rintro B ⟨n, rfl⟩
      exact ⟨{n}, by simp [f, g]⟩
    · apply MeasurableSpace.generateFrom_le
      rintro B ⟨F, rfl⟩
      exact hm F
  · rintro B ⟨F, rfl⟩
    exact hm F

/-- Rectangle equality gives equality of the two fibre masses for each measurable set. -/
lemma fiber_mass_ae_eq (hrect : NodeFiberRectangleStatement)
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y) (hΦ : Measurable Φ)
    (κ : Kernel Y X) [IsMarkovKernel κ] (hκ : DisintegrationHolds μ Φ κ)
    (Q : Kernel X X) [IsMarkovKernel Q] (hQ : Preserves μ Φ Q)
    (L : X → ℝ≥0∞) (hLm : Measurable L) (hL : Q ∘ₘ μ = μ.withDensity L)
    {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ y ∂(μ.map Φ), (∫⁻ x in B, L x ∂(κ y)) = (Q ∘ₖ κ) y B := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (hLm.setLIntegral_kernel hB) ((Q ∘ₖ κ).measurable_coe hB)
  intro A hA _
  rw [hrect μ Φ hΦ κ hκ Q hQ L hLm hL A B hA hB]
  exact Measure.compProd_apply_prod hA hB

/-- N7b: identify all fibre measures and normalize their densities on one conull set. -/
theorem node_fiber_conull : NodeFiberConullStatement := by
  intro hrect X Y _ _ _ μ _ Φ hΦ κ _ hκ Q _ hQ L hLm hL
  obtain ⟨C, hCct, hCpi, hCu, hCgen, hCm⟩ :=
    exists_countable_fiber_pi_system (X := X)
  have hmass : ∀ B ∈ C,
      ∀ᵐ y ∂(μ.map Φ), (∫⁻ x in B, L x ∂(κ y)) = (Q ∘ₖ κ) y B :=
    fun B hB => fiber_mass_ae_eq hrect μ Φ hΦ κ hκ Q hQ L hLm hL (hCm B hB)
  have hall : ∀ᵐ y ∂(μ.map Φ), ∀ B ∈ C,
      (∫⁻ x in B, L x ∂(κ y)) = (Q ∘ₖ κ) y B :=
    (ae_ball_iff hCct).2 hmass
  filter_upwards [hall] with y hy
  have hnorm : ∫⁻ x, L x ∂(κ y) = 1 := by
    simpa using hy Set.univ hCu
  refine ⟨?_, hnorm⟩
  have hwhole : (Q ∘ₖ κ) y Set.univ = ((κ y).withDensity L) Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa using (hy Set.univ hCu).symm
  have heq : (Q ∘ₖ κ) y = (κ y).withDensity L := by
    apply ext_of_generate_finite C hCgen hCpi
    · intro B hB
      rw [withDensity_apply _ (hCm B hB)]
      exact (hy B hB).symm
    · exact hwhole
  exact heq

end SFLean.Variance

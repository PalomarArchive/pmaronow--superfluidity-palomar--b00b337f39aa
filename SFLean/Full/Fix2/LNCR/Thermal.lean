module

public import SFLean.Full.NCRI.SupplyAssembly

@[expose] public section

/-! The spatial tuple is selected once, before the probability base or the container.
The literal first-slab bound is retained without any change to its tests or window.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Fix2.LNCR
open SFLean.Full.NCRI

/-- A witness carries both the bridge ranges and the actual thermal bound. -/
def selectedSpatial (s : Spatial) : Prop :=
  bridgeSpatial s ∧ ContainerJointSupplyStatement s

/-- Proposition `prop:thermal-container`, P:3272–3276, 3326–3346, 3428–3442.
Existence of one tuple replaces an unrestricted tuple as the thermal input.
The bound inside this definition still fixes H before time before density,
uses depth 64, and tests the six literal unconditional certificate conditions.
-/
def ContainerJointSupplyStatementV2 : Prop :=
  ∃ s : Spatial, selectedSpatial s

/-- Selection of a common time after H, allowing any prescribed positive cap. -/
def SupplySelectionStatementV2 (s : Spatial) : Prop :=
  selectedSpatial s → DeterministicSupplyStatement s →
  ∀ p ∈ Ioo (0 : ℝ) 1, ∀ cap : ℝ → ℝ, (∀ H > 0, 0 < cap H) →
    ∃ H : ℝ, 0 < H ∧ ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ cap H ∧
      ∃ D₀ : ℝ, 2 < D₀ ∧ jointAt s p H t D₀ ∧ deterministicSupply s H t D₀

theorem supply_selection_v2 (s : Spatial) : SupplySelectionStatementV2 s := by
  intro hs hDet
  exact supply_selection s hs.2 hDet

theorem supply_selection_from_v2 (hSupply : ContainerJointSupplyStatementV2)
    (hDet : ∀ s : Spatial, bridgeSpatial s → DeterministicSupplyStatement s) :
    ∃ s : Spatial, selectedSpatial s ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ cap : ℝ → ℝ, (∀ H > 0, 0 < cap H) →
        ∃ H : ℝ, 0 < H ∧ ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ cap H ∧
          ∃ D₀ : ℝ, 2 < D₀ ∧ jointAt s p H t D₀ ∧ deterministicSupply s H t D₀ := by
  obtain ⟨s, hs⟩ := hSupply
  exact ⟨s, hs, supply_selection_v2 s hs (hDet s hs.1)⟩

/-- The strict close-count test is impossible when its threshold is nonpositive. -/
theorem certificate_impossible_of_theta_nonpos {N : ℕ} (s : Spatial)
    (H D α t : ℝ) (v : Cell) (x : ConfigurationPath N)
    (hθ : s.theta ≤ 0) (hD : 0 ≤ D) : ¬certificate s H D α t v x := by
  intro h
  have hc := h.2.1
  have hn : (0 : ℝ) ≤ ((closeLabels s D v (x 0)).card : ℝ) := Nat.cast_nonneg _
  have hθD : s.theta * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ hD
  linarith

/-- A single failed certificate has probability one under any normalized law. -/
theorem single_failure_mass_one {N : ℕ} (s : Spatial) (H D α t : ℝ) (v : Cell)
    (μ : Measure (ConfigurationPath N)) [IsProbabilityMeasure μ]
    (hθ : s.theta ≤ 0) (hD : 0 ≤ D) :
    μ {x | ∀ w ∈ ({v} : Finset Cell), ¬certificate s H D α t w x} = 1 := by
  have he : {x : ConfigurationPath N |
      ∀ w ∈ ({v} : Finset Cell), ¬certificate s H D α t w x} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro w hw
    exact certificate_impossible_of_theta_nonpos s H D α t w x hθ hD
  rw [he, measure_univ]

theorem no_single_failure_bound {N : ℕ} (s : Spatial) (H D α t p : ℝ) (v : Cell)
    (μ : Measure (ConfigurationPath N)) [IsProbabilityMeasure μ]
    (hθ : s.theta ≤ 0) (hD : 0 ≤ D) (hp : p < 1) :
    ¬μ {x | ∀ w ∈ ({v} : Finset Cell), ¬certificate s H D α t w x} ≤
      ENNReal.ofReal (p ^ ({v} : Finset Cell).card) := by
  rw [single_failure_mass_one s H D α t v μ hθ hD]
  simpa only [Finset.card_singleton, pow_one] using
    (not_le_of_gt (ENNReal.ofReal_lt_one.mpr hp))

/-- The numerical bridge predicate permits occupation thresholds exceeding density. -/
def largeOccupationSpatial : Spatial :=
  ⟨2, 2, 1/10, 1/2, max 1 regularityThreshold⟩

theorem large_occupation_bridge_ranges : bridgeSpatial largeOccupationSpatial := by
  constructor
  · refine ⟨by norm_num [largeOccupationSpatial], by norm_num [largeOccupationSpatial],
      by norm_num [largeOccupationSpatial], by norm_num [largeOccupationSpatial],
      by norm_num [largeOccupationSpatial], ?_⟩
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  · exact le_max_right _ _

end SFLean.Full.Fix2.LNCR

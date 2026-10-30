module

public import SFLean.W.RESID205.Features
public import SFLean.W.RESID205.Rectangular
public import SFLean.W.THW025.RetainedMarginal

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID205
open Thermal.Energy

theorem feature_self_inner {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) {X Y : Config j}
    (hX : MemLp (fun z => featureInput (le_refl j) σ (z,X)) 2 (featureLaw g (j-j)))
    (hY : MemLp (fun z => featureInput (le_refl j) σ (z,Y)) 2 (featureLaw g (j-j))) :
    inner ℂ (feature (le_refl j) σ Y) (feature (le_refl j) σ X) =
      stateKernel σ X Y := by
  have hmass : configLaw g (j-j) univ = 1 :=
    THW025.configLaw_empty_univ g (j-j) (Nat.sub_self j)
  simpa only [THW025.joinConfig_self, integral_const, measureReal_def, hmass,
    ENNReal.toReal_one, one_smul] using feature_inner (le_refl j) hσ hX hY

/-- Positivity upgrades the given relation to equality on a product of conull sets. -/
theorem marginal_rectangular {g : Geometry} {k j : ℕ} (hk : k ≤ j)
    {σ : State g j} {τ : State g k}
    (hσ : spectralStateValid σ) (hτ : spectralStateValid τ)
    (hm : coordinateMarginal hk σ τ) :
    ∃ s : Set (Config k), (∀ᵐ X ∂configLaw g k, X ∈ s) ∧
      ∀ X ∈ s, ∀ Y ∈ s, stateKernel τ X Y =
        ∫ Z, stateKernel σ (joinConfig hk X Z) (joinConfig hk Y Z)
          ∂configLaw g (j-k) := by
  let := THW008.configLaw_sigmaFinite g (j-k)
  let := THW008.configLaw_sigmaFinite g (k-k)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hs := feature_good hk hσ
  have ht := feature_good (le_refl k) hτ
  have hgram : ∀ᵐ X ∂configLaw g k, ∀ᵐ Y ∂configLaw g k,
      inner ℂ (feature (le_refl k) τ Y) (feature (le_refl k) τ X) =
        inner ℂ (feature hk σ Y) (feature hk σ X) := by
    filter_upwards [hs, ht, hm] with X hX tX mX
    filter_upwards [hs, ht, mX] with Y hY tY mY
    rw [feature_self_inner hτ tX tY, feature_inner hk hσ hX hY]
    exact mY.2
  obtain ⟨s, hsfull, hrect⟩ := gram_rectangular
    (feature_stronglyMeasurable (le_refl k) τ)
    (feature_stronglyMeasurable hk σ) hgram
  refine ⟨{X | X ∈ s ∧
      MemLp (fun z => featureInput hk σ (z,X)) 2 (featureLaw g (j-k)) ∧
      MemLp (fun z => featureInput (le_refl k) τ (z,X)) 2 (featureLaw g (k-k))},
    ?_, ?_⟩
  · filter_upwards [hsfull, hs, ht] with X hX hS hT
    exact ⟨hX, hS, hT⟩
  · intro X hX Y hY
    rw [← feature_self_inner hτ hX.2.2 hY.2.2, hrect X hX.1 Y hY.1]
    exact feature_inner hk hσ hX.2.1 hY.2.1

/-- The rectangular equality can be evaluated at configurations sharing discarded coordinates. -/
theorem marginal_shared_coordinates {g : Geometry} {i k j : ℕ}
    (hi : i ≤ k) (hk : k ≤ j) {σ : State g j} {τ : State g k}
    (hσ : spectralStateValid σ) (hτ : spectralStateValid τ)
    (hm : coordinateMarginal hk σ τ) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i, ∀ᵐ W ∂configLaw g (k-i),
      stateKernel τ (joinConfig hi X W) (joinConfig hi Y W) =
        ∫ Z, stateKernel σ (joinConfig hk (joinConfig hi X W) Z)
          (joinConfig hk (joinConfig hi Y W) Z) ∂configLaw g (j-k) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g (k-i)
  obtain ⟨s, hs, hrect⟩ := marginal_rectangular hk hσ hτ hm
  have hj : ∀ᵐ X ∂configLaw g i, ∀ᵐ W ∂configLaw g (k-i),
      joinConfig hi X W ∈ s := Measure.ae_ae_of_ae_prod
    ((THW008.joinConfig_measurePreserving g hi).quasiMeasurePreserving.ae hs)
  filter_upwards [hj] with X hX
  filter_upwards [hj] with Y hY
  filter_upwards [hX, hY] with W hXW hYW
  exact hrect _ hXW _ hYW

end SFLean.Full.W.RESID205

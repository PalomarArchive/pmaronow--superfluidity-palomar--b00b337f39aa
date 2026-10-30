module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX017

open SFLean.Full.Normal SFLean.Full.Operators

/-- Sum a uniform bound on a two-index frame against arbitrary nonnegative weights. -/
theorem weighted_frame_sum_le {ι κ ρ : Type*} (w : ρ → ℝ≥0∞)
    (c : ι → κ → ρ → ℝ≥0∞) (C : ℝ≥0∞)
    (hframe : ∀ r, (∑' i, ∑' j, c i j r) ≤ C) :
    (∑' i, ∑' j, ∑' r, w r * c i j r) ≤ (∑' r, w r) * C := by
  calc
    (∑' i, ∑' j, ∑' r, w r * c i j r) =
        ∑' i, ∑' r, ∑' j, w r * c i j r := by
      exact tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' r, ∑' i, ∑' j, w r * c i j r := ENNReal.tsum_comm
    _ = ∑' r, w r * (∑' i, ∑' j, c i j r) := by
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' r, w r * C :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hframe r) (w r)
    _ = (∑' r, w r) * C := ENNReal.tsum_mul_right

/-- The all-mode insertion frame bound summed over the distinguished heat spectrum. -/
theorem HeatFrameTonelliStatement_holds : SFLean.Full.Normal.HeatFrameTonelliStatement := by
  intro hdomain hspectrum hframe n hn L a β ha hβ he hne
  have hnew := hdomain n L a ha he hne
  obtain ⟨hexists, hheat⟩ := hspectrum n L a ha hnew
  have hspec : IsMinmaxEigenfamily (distinguishedDomain n L a) kinetic kineticPair
      (distinguishedEigenJet n L a) :=
    spectralJets_spec (distinguishedDomain n L a) kinetic kineticPair hexists
  have hunit (r : ℕ) : ‖scalar (distinguishedEigenJet n L a r)‖ = 1 :=
    hspec.2.2.1.norm_eq_one r
  have hbound (r : ℕ) :
      (∑' k, ∑' p : Fin 3 → ℤ,
        ENNReal.ofReal (‖inner ℂ (scalar (trialJet n L a k p))
          (scalar (distinguishedEigenJet n L a r))‖ ^ 2)) ≤
        ENNReal.ofReal (1 / (1 - exclusion n L a)) := by
    have hmem : scalar (distinguishedEigenJet n L a r) ∈
        physicalSpace (distinguishedDomain n L a) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨distinguishedEigenJet n L a r, hspec.2.1 r, rfl⟩)
    have hb := hframe n hn L a ha he hne
      ⟨scalar (distinguishedEigenJet n L a r), hmem⟩
    simpa only [hunit r, one_pow] using hb
  have hden : 0 < 1 - exclusion n L a := sub_pos.mpr he
  calc
    (∑' k, ∑' p : Fin 3 → ℤ, ∑' r, distinguishedWeight n L a β r *
        ENNReal.ofReal (‖inner ℂ (scalar (trialJet n L a k p))
          (scalar (distinguishedEigenJet n L a r))‖ ^ 2)) ≤
        (∑' r, distinguishedWeight n L a β r) *
          ENNReal.ofReal (1 / (1 - exclusion n L a)) :=
      weighted_frame_sum_le _ _ _ hbound
    _ = distinguishedHeat n L a β * ENNReal.ofReal (1 / (1 - exclusion n L a)) := rfl
    _ = ENNReal.ofReal ((distinguishedHeat n L a β).toReal / (1 - exclusion n L a)) := by
      rw [ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_div_of_pos hden,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal (hheat β hβ).2]
      simp only [div_eq_mul_inv, one_mul]

end SFLean.Full.W.NIX017

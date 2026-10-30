module

public import SFLean.Full.Thermal.Energy.EntropyInterface
public import SFLean.Full.Entropy.Spectra

@[expose] public section

/-! Scalar entropy sums and dominated spectral limits for the thermal state model. -/

noncomputable section

open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.THW016

open SFLean.Full.Thermal.Energy Filter

variable {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point} {σ : State g j}

theorem stateValid_spectral (hσ : stateValid r O σ) : spectralStateValid σ := by
  exact ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem weight_mem_Icc (hσ : spectralStateValid σ) (k : ℕ) :
    σ.weight k ∈ Set.Icc 0 1 := by
  refine ⟨hσ.1 k, ?_⟩
  simpa only [hσ.2.1.tsum_eq] using
    hσ.2.1.summable.le_tsum k (fun l _ => hσ.1 l)

theorem entropy_term_nonneg (hσ : spectralStateValid σ) (k : ℕ) :
    0 ≤ Real.negMulLog (σ.weight k) :=
  Real.negMulLog_nonneg (weight_mem_Icc hσ k).1 (weight_mem_Icc hσ k).2

theorem entropy_nonneg (σ : State g j) : 0 ≤ entropy σ := ENNReal.toReal_nonneg

theorem entropy_terms_summable (hσ : spectralStateValid σ) (hf : finiteEntropy σ) :
    Summable (fun k => Real.negMulLog (σ.weight k)) := by
  have h := ENNReal.summable_toReal hf
  change Summable (fun k => (ENNReal.ofReal (Real.negMulLog (σ.weight k))).toReal) at h
  simpa only [ENNReal.toReal_ofReal (entropy_term_nonneg hσ _)] using h

theorem finiteEntropy_iff_summable (hσ : spectralStateValid σ) :
    finiteEntropy σ ↔ Summable (fun k => Real.negMulLog (σ.weight k)) := by
  refine ⟨entropy_terms_summable hσ, fun h => ?_⟩
  exact h.tsum_ofReal_ne_top

theorem hasSum_entropy (hσ : spectralStateValid σ) (hf : finiteEntropy σ) :
    HasSum (fun k => Real.negMulLog (σ.weight k)) (entropy σ) := by
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ofReal_ne_top)] at h
  change HasSum (fun k => (ENNReal.ofReal (Real.negMulLog (σ.weight k))).toReal)
    (entropy σ) at h
  simpa only [ENNReal.toReal_ofReal (entropy_term_nonneg hσ _)] using h

theorem entropy_eq_tsum (hσ : spectralStateValid σ) (hf : finiteEntropy σ) :
    entropy σ = ∑' k, Real.negMulLog (σ.weight k) :=
  (hasSum_entropy hσ hf).tsum_eq.symm

theorem finiteEntropy_of_weight_le {g' : Geometry} {i : ℕ} {τ : State g' i}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ) (hτ : spectralStateValid τ)
    {C : ℝ} (hC : 1 ≤ C) (hdom : ∀ k, τ.weight k ≤ C * σ.weight k) :
    finiteEntropy τ := by
  apply (finiteEntropy_iff_summable hτ).2
  exact Summable.of_nonneg_of_le (entropy_term_nonneg hτ)
    (fun k => SFLean.Full.Entropy.scalar_entropy_envelope C _ _ hC
      (weight_mem_Icc hσ k) (weight_mem_Icc hτ k) (hdom k))
    ((hσ.2.1.summable.add (entropy_terms_summable hσ hf)).mul_left C)

/-- Spectral domination supplies eventual finite entropy as part of the proof. -/
theorem entropy_tendsto_of_dominated_weights {g' : Geometry} {i : ℕ}
    (hσ : spectralStateValid σ) (hf : finiteEntropy σ)
    (τ : ℕ → State g' i) (hτ : ∀ n, spectralStateValid (τ n))
    (C : ℝ) (hC : 1 ≤ C)
    (hdom : ∀ᶠ n in atTop, ∀ k, (τ n).weight k ≤ C * σ.weight k)
    (hlim : ∀ k, Tendsto (fun n => (τ n).weight k) atTop (𝓝 (σ.weight k))) :
    Tendsto (fun n => entropy (τ n)) atTop (𝓝 (entropy σ)) := by
  have hfinite : ∀ᶠ n in atTop, finiteEntropy (τ n) :=
    hdom.mono (fun n hn => finiteEntropy_of_weight_le hσ hf (hτ n) hC hn)
  have h := SFLean.Full.Entropy.dominated_entropy_limit σ.weight (fun n => (τ n).weight) C hC
    (weight_mem_Icc hσ) hσ.2.1.summable (entropy_terms_summable hσ hf)
    (fun n => weight_mem_Icc (hτ n)) hdom hlim
  rw [← entropy_eq_tsum hσ hf] at h
  apply h.congr'
  filter_upwards [hfinite] with n hn
  exact (entropy_eq_tsum (hτ n) hn).symm

end SFLean.Full.W.THW016

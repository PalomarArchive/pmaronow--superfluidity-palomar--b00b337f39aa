module

public import SFLean.Full.Thermal.Spatial.Localization
public import SFLean.W.THW062.CrossEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.InnerProductSpace.Subspace

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.THW062

open Thermal.Energy Thermal.Spatial

theorem spectralStateValid_of_stateValid {g : Geometry} {J : ℕ} {r : ℝ}
    {O : Set Point} {σ : State g J} (hσ : stateValid r O σ) : spectralStateValid σ := by
  exact ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem spectral_weight_mem_Icc {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (k : ℕ) : σ.weight k ∈ Set.Icc 0 1 := by
  refine ⟨hσ.1 k, ?_⟩
  simpa only [hσ.2.1.tsum_eq] using
    hσ.2.1.summable.le_tsum k (fun l _ => hσ.1 l)

theorem summable_entropy_terms {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (hS : finiteEntropy σ) :
    Summable (fun k => Real.negMulLog (σ.weight k)) := by
  have h := ENNReal.summable_toReal hS
  exact h.congr fun k => ENNReal.toReal_ofReal
    (Real.negMulLog_nonneg (spectral_weight_mem_Icc hσ k).1
      (spectral_weight_mem_Icc hσ k).2)

theorem finiteEntropy_iff_summable_entropy_terms {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) :
    finiteEntropy σ ↔ Summable (fun k => Real.negMulLog (σ.weight k)) := by
  exact ⟨summable_entropy_terms hσ, fun h => h.tsum_ofReal_ne_top⟩

theorem entropy_eq_tsum {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (_hS : finiteEntropy σ) :
    entropy σ = ∑' k, Real.negMulLog (σ.weight k) := by
  rw [entropy, entropyMass, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  exact ENNReal.toReal_ofReal
    (Real.negMulLog_nonneg (spectral_weight_mem_Icc hσ k).1
      (spectral_weight_mem_Icc hσ k).2)

theorem hasSum_entropy_terms {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (hS : finiteEntropy σ) :
    HasSum (fun k => Real.negMulLog (σ.weight k)) (entropy σ) := by
  rw [entropy_eq_tsum hσ hS]
  exact (summable_entropy_terms hσ hS).hasSum

theorem positive_spectral_vectors_orthonormal {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) :
    Orthonormal ℂ (fun k : {k : ℕ // 0 < σ.weight k} => (σ.vector k.val).1) := by
  refine ⟨fun k => hσ.2.2.1 k.val k.property, ?_⟩
  intro k l hkl
  exact hσ.2.2.2 k.val l.val k.property l.property
    (fun h => hkl (Subtype.ext h))

theorem positive_weights_hasSum {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) :
    HasSum (fun k : {k : ℕ // 0 < σ.weight k} => σ.weight k.val) 1 := by
  apply (hasSum_subtype_iff_of_support_subset (s := {k | 0 < σ.weight k}) ?_).mpr hσ.2.1
  intro k hk
  exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)

theorem positive_entropy_hasSum {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (hS : finiteEntropy σ) :
    HasSum (fun k : {k : ℕ // 0 < σ.weight k} => Real.negMulLog (σ.weight k.val))
      (entropy σ) := by
  apply (hasSum_subtype_iff_of_support_subset (s := {k | 0 < σ.weight k}) ?_).mpr
    (hasSum_entropy_terms hσ hS)
  intro k hk
  have hw : σ.weight k ≠ 0 := by
    intro hz
    exact hk (by simp [hz])
  exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hw)

/-- A scalar cross-entropy bound for the image of the state's positive spectrum. -/
theorem state_entropy_le_crossEntropy {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (hS : finiteEntropy σ)
    (H : Submodule ℂ (Scalar g J))
    (hmem : ∀ k : {k : ℕ // 0 < σ.weight k}, (σ.vector k.val).1 ∈ H)
    {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : H →ₗᵢ[ℂ] E) (b : HilbertBasis K ℂ E)
    {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (hqsum : HasSum q 1)
    (hsupport : ∀ (i : {i : ℕ // 0 < σ.weight i}) k, q k = 0 →
      ‖inner ℂ (b k) (V ⟨(σ.vector i.val).1, hmem i⟩)‖ ^ 2 * σ.weight i.val = 0)
    {C : ℝ} (hC : HasSum (fun k =>
      (∑' i : {i : ℕ // 0 < σ.weight i},
        ‖inner ℂ (b k) (V ⟨(σ.vector i.val).1, hmem i⟩)‖ ^ 2 * σ.weight i.val) *
        (-Real.log (q k))) C) : entropy σ ≤ C := by
  have hv := ((positive_spectral_vectors_orthonormal hσ).codRestrict H hmem).comp_linearIsometry V
  exact entropy_le_crossEntropy_of_orthonormal hv b (fun i => hσ.1 i.val)
    (positive_weights_hasSum hσ) hq hqsum hsupport (positive_entropy_hasSum hσ hS) hC

theorem entropy_nonneg {g : Geometry} {J : ℕ} (σ : State g J) : 0 ≤ entropy σ :=
  ENNReal.toReal_nonneg

theorem entropy_eq_zero_of_zero_one_weights {g : Geometry} {J : ℕ}
    (σ : State g J) (hw : ∀ k, σ.weight k = 0 ∨ σ.weight k = 1) :
    finiteEntropy σ ∧ entropy σ = 0 := by
  have hz : entropyMass σ = 0 := by
    unfold entropyMass
    apply ENNReal.tsum_eq_zero.mpr
    intro k
    rcases hw k with h | h <;> simp [h]
  simp only [finiteEntropy, entropy, hz, ne_eq, ENNReal.zero_ne_top, not_false_eq_true,
    ENNReal.toReal_zero, and_self]

theorem colorEntropy_eq_sum_negMulLog {g : Geometry} {J : ℕ}
    (l : LocalizationData g J) : colorEntropy l = ∑ j, Real.negMulLog (l.weight j) := by
  rw [colorEntropy, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Real.negMulLog, neg_mul]

theorem color_weight_mem_Icc {p : Parameters} {J : ℕ} {O : Set Point}
    {l : LocalizationData p.geometry J} (hl : localizationValid p O l)
    (j : Fin (J+1)) : l.weight j ∈ Set.Icc 0 1 := by
  refine ⟨hl.1 j, ?_⟩
  calc
    l.weight j ≤ ∑ i, l.weight i :=
      Finset.single_le_sum (fun i _ => hl.1 i) (Finset.mem_univ j)
    _ = 1 := hl.2.1

theorem colorEntropy_nonneg {p : Parameters} {J : ℕ} {O : Set Point}
    {l : LocalizationData p.geometry J} (hl : localizationValid p O l) :
    0 ≤ colorEntropy l := by
  rw [colorEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun j _ =>
    Real.negMulLog_nonneg (color_weight_mem_Icc hl j).1 (color_weight_mem_Icc hl j).2

theorem localized_entropy_sum_nonneg {p : Parameters} {J : ℕ} {O : Set Point}
    {l : LocalizationData p.geometry J} (hl : localizationValid p O l) :
    0 ≤ ∑ j, l.weight j * (entropy (l.inside j) + entropy (l.outside j)) := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hl.1 j)
    (add_nonneg (entropy_nonneg _) (entropy_nonneg _))

theorem colorEntropy_bound_of_entropy_zero {p : Parameters} {J : ℕ} {O : Set Point}
    {σ : State p.geometry J} {l : LocalizationData p.geometry J}
    (hl : localizationValid p O l) (hS : entropy σ = 0) :
    entropy σ ≤ colorEntropy l +
      ∑ j, l.weight j * (entropy (l.inside j) + entropy (l.outside j)) := by
  rw [hS]
  exact add_nonneg (colorEntropy_nonneg hl) (localized_entropy_sum_nonneg hl)

theorem colorEntropy_bound_of_zero_one_weights {p : Parameters} {J : ℕ} {O : Set Point}
    {σ : State p.geometry J} {l : LocalizationData p.geometry J}
    (hl : localizationValid p O l) (hw : ∀ k, σ.weight k = 0 ∨ σ.weight k = 1) :
    entropy σ ≤ colorEntropy l +
      ∑ j, l.weight j * (entropy (l.inside j) + entropy (l.outside j)) :=
  colorEntropy_bound_of_entropy_zero hl (entropy_eq_zero_of_zero_one_weights σ hw).2

end SFLean.Full.W.THW062

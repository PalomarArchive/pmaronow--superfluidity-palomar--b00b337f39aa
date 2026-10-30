module

public import SFLean.W.RESID214.Mass

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.RESID214
open SFLean.Full.Entropy SFLean.Full.W.ACAL43

def normalizedCell (S D : Operator ℕ) (q : ℝ) : Operator ℕ :=
  if 0 < q then q⁻¹ • S else D

theorem normalizedCell_density {S D : Operator ℕ} {q : ℝ}
    (hS : S.IsPositive) (hs : HasSum (SFLean.Full.Entropy.diagonal (coordinateBasis ℕ) S) q)
    (hD : Density (coordinateBasis ℕ) D) :
    Density (coordinateBasis ℕ) (normalizedCell S D q) := by
  classical
  by_cases hq : 0 < q
  · rw [normalizedCell, ite_eq_left hq]
    refine ⟨?_, ?_⟩
    · rw [RCLike.real_smul_eq_coe_smul (K := ℂ) q⁻¹ S]
      exact hS.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hq.le))
    · have hh := hs.mul_left q⁻¹
      rw [inv_mul_cancel₀ hq.ne'] at hh
      convert hh using 1
      funext i
      exact SFLean.Full.W.ENW025.diagonal_real_smul _ S q⁻¹ i
  · simpa only [normalizedCell, ite_eq_right hq] using hD

theorem mass_smul_normalizedCell {S D : Operator ℕ} {q : ℝ}
    (hS : S.IsPositive) (hs : HasSum (SFLean.Full.Entropy.diagonal (coordinateBasis ℕ) S) q)
    (hq : 0 ≤ q) : q • normalizedCell S D q = S := by
  classical
  by_cases hp : 0 < q
  · simp only [normalizedCell, ite_eq_left hp, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · have hz : q = 0 := le_antisymm (le_of_not_gt hp) hq
    have hn := Vendor.QuantumTrace.norm_le_trace (coordinateBasis ℕ) hS hs
    have hzero : S = 0 := norm_eq_zero.mp (le_antisymm (hz ▸ hn) (norm_nonneg _))
    rw [hz]
    exact (zero_smul ℝ _).trans hzero.symm

theorem normalizedCell_pair {S D : Operator ℕ} {q : ℝ} (hq : 0 < q)
    (x y : Hilbert ℕ) :
    inner ℂ x (normalizedCell S D q y) = inner ℂ x (S y) / (q : ℂ) := by
  rw [normalizedCell, ite_eq_left hq, RCLike.real_smul_eq_coe_smul (K := ℂ) q⁻¹ S,
    smul_apply, inner_smul_right, RCLike.ofReal_inv, RCLike.ofReal_eq_complex_ofReal]
  ring

theorem operator_matrix_ext {S T : Operator ℕ}
    (h : ∀ m n, inner ℂ (coordinateBasis ℕ m) (S (coordinateBasis ℕ n)) =
      inner ℂ (coordinateBasis ℕ m) (T (coordinateBasis ℕ n))) : S = T := by
  apply ContinuousLinearMap.ext_on (s := range (coordinateBasis ℕ))
    ((Submodule.dense_iff_topologicalClosure_eq_top).mpr (coordinateBasis ℕ).dense_span)
  rintro _ ⟨n, rfl⟩
  exact basis_inner_ext (coordinateBasis ℕ) (fun m => h m n)

theorem mixture_normalizedCell {k : ℕ} (S : Fin k → Operator ℕ) (D : Operator ℕ)
    (q c : Fin k → ℝ) (hS : ∀ i, (S i).IsPositive)
    (hs : ∀ i, HasSum (SFLean.Full.Entropy.diagonal (coordinateBasis ℕ) (S i)) (q i))
    (hq : ∀ i, 0 ≤ q i) :
    mixture (fun i => q i * c i) (fun i => normalizedCell (S i) D (q i)) =
      ∑ i, c i • S i := by
  unfold mixture
  apply Finset.sum_congr rfl
  intro i _
  change (q i * c i) • normalizedCell (S i) D (q i) = _
  rw [mul_comm, mul_smul, mass_smul_normalizedCell (hS i) (hs i) (hq i)]

end SFLean.Full.W.RESID214

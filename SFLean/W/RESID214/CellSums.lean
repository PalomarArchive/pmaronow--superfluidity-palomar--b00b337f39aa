module

public import SFLean.W.RESID214.Normalization
public import SFLean.W.RESID214.Partition

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.RESID214
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.ACAL43

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem cellSandwich_sum_pair {v : ℕ → Lp ℂ 2 μ} (hv : Orthonormal ℂ v)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1)
    {k : ℕ} {G : α → ℝ} (hG : Measurable G) (a : Fin k → ℝ)
    (ha : Function.Injective a) (hcover : range G ⊆ range a) (m n : ℕ) :
    inner ℂ (coordinateBasis ℕ m)
      ((∑ i, cellSandwich (rootSynthesis hv w hw hs)
        (profileCell G a i) (profileCell_measurable hG a i)) (coordinateBasis ℕ n)) =
      (w n : ℂ) * inner ℂ (v m) (v n) := by
  simp only [sum_apply, inner_sum, cellSandwich_basis]
  rw [← Finset.mul_sum, ← finiteProfile_integral hG a ha hcover
    (SFLean.Full.W.THW007.scalar_pair_integrable (v m) (v n)),
    ← SFLean.Full.W.THW007.scalar_inner_integral]
  by_cases hmn : m = n
  · subst m
    rw [show (Real.sqrt (w n) : ℂ) * (Real.sqrt (w n) : ℂ) = (w n : ℂ) by
      exact_mod_cast Real.mul_self_sqrt (hw n)]
  · rw [hv.inner_eq_zero hmn]
    simp only [mul_zero]

theorem cellSandwich_weighted_sum_pair {v : ℕ → Lp ℂ 2 μ} (hv : Orthonormal ℂ v)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1)
    {k : ℕ} {G : α → ℝ} (hG : Measurable G) (a : Fin k → ℝ)
    (ha : Function.Injective a) (hcover : range G ⊆ range a) (M : ℝ) (m n : ℕ) :
    inner ℂ (coordinateBasis ℕ m)
      ((∑ i, (Real.exp (2 * a i) / M) •
        cellSandwich (rootSynthesis hv w hw hs)
          (profileCell G a i) (profileCell_measurable hG a i)) (coordinateBasis ℕ n)) =
      (Real.sqrt (w m) : ℂ) * (Real.sqrt (w n) : ℂ) *
        (∫ x, (Real.exp (2 * G x) : ℂ) * (star (v m x) * v n x) ∂μ) / (M : ℂ) := by
  have hint := finiteProfile_weighted_integral hG a ha hcover
    (fun t => (Real.exp (2 * t) : ℂ))
    (SFLean.Full.W.THW007.scalar_pair_integrable (v m) (v n))
  simp only [sum_apply, inner_sum, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_apply, inner_smul_right, RCLike.ofReal_eq_complex_ofReal, cellSandwich_basis, Complex.ofReal_div]
  rw [hint.2, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

end SFLean.Full.W.RESID214

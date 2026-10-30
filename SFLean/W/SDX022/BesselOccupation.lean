module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.SDX022

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem real_quadratic_term (a : ℝ) (z : ℂ) :
    ((a : ℂ) * star z * z).re = a * ‖z‖ ^ 2 := by
  rw [mul_assoc, Complex.star_def, Complex.conj_mul']
  norm_cast

theorem basis_coefficients_hasSum (b : HilbertBasis I ℂ H) (f : H) :
    HasSum (fun i => ‖inner ℂ (b i) f‖ ^ 2) (‖f‖ ^ 2) := by
  convert Complex.hasSum_re (b.hasSum_inner_mul_inner f f) using 1
  · ext i
    rw [← inner_conj_symm (b i) f, Complex.mul_conj']
    norm_cast
    simp [norm_inner_symm]
  · rw [inner_self_eq_norm_sq_to_K]
    norm_cast

variable [CompleteSpace H]

theorem occupation_mem_Icc (K : Hamiltonian H I) {k : ℕ} (v : Fin k → H)
    (hv : Orthonormal ℂ v) (i : I) : occupation K v i ∈ Icc 0 1 := by
  refine ⟨Finset.sum_nonneg (fun j _ => sq_nonneg _), ?_⟩
  have h := hv.sum_inner_products_le (K.basis i) (s := Finset.univ)
  simpa only [occupation, norm_inner_symm (K.basis i),
    K.basis.orthonormal.norm_eq_one, one_pow] using h

theorem occupation_hasSum (K : Hamiltonian H I) {k : ℕ} (v : Fin k → H)
    (hv : Orthonormal ℂ v) : HasSum (occupation K v) (k : ℝ) := by
  change HasSum (fun i => ∑ j, ‖inner ℂ (K.basis i) (v j)‖ ^ 2) (k : ℝ)
  have h := hasSum_sum (s := Finset.univ)
    (fun j (_ : j ∈ Finset.univ) => basis_coefficients_hasSum K.basis (v j))
  simpa only [hv.norm_eq_one, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h

theorem formValue_hasSum (K : Hamiltonian H I)
    (hpair : FormDomainPairSummabilityStatement K) (hK : HeatRegular K)
    (f : H) (hf : f ∈ formDomain K) :
    HasSum (fun i => K.energy i * ‖inner ℂ (K.basis i) f‖ ^ 2) (formValue K f) := by
  simpa only [formValue, formPair, real_quadratic_term] using
    Complex.hasSum_re (hpair hK f hf f hf).hasSum

theorem BesselOccupationStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.BesselOccupationStatement K := by
  intro hpair hK k v hv hD
  have hs := hasSum_sum (s := Finset.univ)
    (fun j (_ : j ∈ Finset.univ) => formValue_hasSum K hpair hK (v j) (hD j))
  have he : HasSum (fun i => K.energy i * occupation K v i)
      (∑ j, formValue K (v j)) := by
    simpa only [occupation, Finset.mul_sum] using hs
  exact ⟨occupation_mem_Icc K v hv, occupation_hasSum K v hv,
    he.summable, he.tsum_eq.symm⟩

end SFLean.Full.W.SDX022

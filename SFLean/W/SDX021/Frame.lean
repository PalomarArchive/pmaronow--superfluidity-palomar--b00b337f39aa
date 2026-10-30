module

public import SFLean.W.SDX021.FormPair
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! Orthonormal frames and the inverse Gram trace of their spectral form. -/
noncomputable section

open scoped BigOperators Matrix

namespace SFLean.Full.W.SDX021

open SFLean.Full.Thermal.Sandwich InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
lemma gram_change {k : ℕ} (v : Fin k → H) (C : Matrix (Fin k) (Fin k) ℂ) :
    gram (fun j => ∑ i, C i j • v i) = Cᴴ * gram v * C := by
  ext i j
  simp only [gram, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul,
    starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [CompleteSpace H] in
lemma inverse_gram_of_orthonormal {k : ℕ} (v : Fin k → H)
    (C : Matrix (Fin k) (Fin k) ℂ)
    (hw : Orthonormal ℂ (fun j => ∑ i, C i j • v i)) :
    (gram v)⁻¹ = C * Cᴴ := by
  have h : Cᴴ * gram v * C = 1 := by
    rw [← gram_change]
    exact Matrix.gram_eq_one_iff_orthonormal.mpr hw
  apply Matrix.inv_eq_left_inv
  have h' := mul_eq_one_comm.mp h
  simpa only [Matrix.mul_assoc] using h'

lemma frame_energy_trace (K : Hamiltonian H I)
    (hsum : FormDomainPairSummabilityStatement K) (hK : HeatRegular K)
    {k : ℕ} (v : Fin k → H) (hv : ∀ i, v i ∈ formDomain K)
    (C : Matrix (Fin k) (Fin k) ℂ)
    (hw : Orthonormal ℂ (fun j => ∑ i, C i j • v i)) :
    (∑ j, formValue K (∑ i, C i j • v i)) =
      ((gram v)⁻¹ * formMatrix K v).trace.re := by
  calc
    (∑ j, formValue K (∑ i, C i j • v i)) =
        (formMatrix K (fun j => ∑ i, C i j • v i)).trace.re := by
      simp [Matrix.trace, formMatrix, formValue]
    _ = (Cᴴ * formMatrix K v * C).trace.re := by
      rw [formMatrix_change K hsum hK v hv C]
    _ = ((C * Cᴴ) * formMatrix K v).trace.re := by
      rw [Matrix.trace_mul_cycle]
    _ = ((gram v)⁻¹ * formMatrix K v).trace.re := by
      rw [inverse_gram_of_orthonormal v C hw]

theorem FrameOrthonormalizationStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.FrameOrthonormalizationStatement K := by
  intro hsum hK k v hv hvD
  classical
  let w : Fin k → H := gramSchmidtNormed ℂ v
  have hw : Orthonormal ℂ w := gramSchmidtNormed_orthonormal hv
  have hspan : Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range v) := by
    dsimp only [w]
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hc : ∀ j, ∃ c : Fin k → ℂ, ∑ i, c i • v i = w j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using hc
  let C : Matrix (Fin k) (Fin k) ℂ := fun i j => c j i
  have hwC : w = fun j => ∑ i, C i j • v i := by
    funext j
    exact (hc j).symm
  refine ⟨w, hw, ?_, ?_⟩
  · intro j
    rw [hwC]
    exact formDomain_sum K v hvD (fun i => C i j)
  · rw [hwC]
    exact frame_energy_trace K hsum hK v hvD C (hwC ▸ hw)

end SFLean.Full.W.SDX021

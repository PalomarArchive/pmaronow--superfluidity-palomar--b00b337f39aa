module

public import SFLean.Full.Thermal.Sandwich.Gram

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology ComplexOrder Matrix
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX018

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem formPair_star (K : Hamiltonian H I) (f g : H) :
    star (formPair K f g) = formPair K g f := by
  unfold formPair
  rw [RCLike.star_def, RCLike.conj_tsum]
  apply tsum_congr
  intro i
  simp [mul_comm, mul_assoc]

theorem formPair_self_eq_real (K : Hamiltonian H I) (f : H) :
    formPair K f f = (formValue K f : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (formPair_star K f f)
    simp only [RCLike.star_def, Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith

theorem formMatrix_hermitian {k : ℕ} (K : Hamiltonian H I) (v : Fin k → H) :
    (formMatrix K v).IsHermitian := by
  exact Matrix.IsHermitian.ext_iff.mpr fun i j => formPair_star K (v j) (v i)

theorem formMatrix_quadratic {k : ℕ} (K : Hamiltonian H I) (v : Fin k → H)
    (h : ∀ i j, Summable (fun a => (K.energy a : ℂ) *
      star (inner ℂ (K.basis a) (v i)) * inner ℂ (K.basis a) (v j)))
    (z : Fin k → ℂ) :
    star z ⬝ᵥ (formMatrix K v *ᵥ z) = formPair K (∑ i, z i • v i) (∑ i, z i • v i) := by
  have hs : ∀ i j, HasSum (fun a => star (z i) *
      ((K.energy a : ℂ) * star (inner ℂ (K.basis a) (v i)) *
        inner ℂ (K.basis a) (v j)) * z j)
      (star (z i) * formPair K (v i) (v j) * z j) :=
    fun i j => ((h i j).hasSum.mul_left _).mul_right _
  have hh := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => hs i j
  have he : (fun a => ∑ i, ∑ j, star (z i) *
      ((K.energy a : ℂ) * star (inner ℂ (K.basis a) (v i)) *
        inner ℂ (K.basis a) (v j)) * z j) =
      (fun a => (K.energy a : ℂ) * star (inner ℂ (K.basis a) (∑ i, z i • v i)) *
        inner ℂ (K.basis a) (∑ i, z i • v i)) := by
    funext a
    simp only [inner_sum, inner_smul_right, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hh
  simpa only [formPair, dotProduct, Matrix.mulVec, formMatrix, Pi.star_apply,
    Finset.mul_sum, mul_assoc] using hh.tsum_eq.symm

end SFLean.Full.W.SDX018

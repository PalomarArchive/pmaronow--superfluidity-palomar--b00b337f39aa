module

public import SFLean.W.SDX018.Polarization
public import SFLean.W.SDX018.FormMatrix

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Topology ComplexOrder Matrix
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX018

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GramDifferentiationStatement_holds (S : SandwichData H I) :
    SFLean.Full.Thermal.Sandwich.GramDifferentiationStatement S := by
  intro hsum hS henergy hdom k v s hs
  have hn (f : H) : DifferentiableAt ℝ (fun t => ‖evolution S t f‖ ^ 2) s := by
    obtain ⟨d, hd, _⟩ := henergy s hs f
    exact hd.differentiableAt
  let D : Matrix (Fin k) (Fin k) ℂ := fun i j =>
    deriv (fun t => gram (fun r => evolution S t (v r)) i j) s
  have hD : ∀ i j, HasDerivAt
      (fun t => gram (fun r => evolution S t (v r)) i j) (D i j) s := by
    intro i j
    exact (differentiableAt_inner_map (evolution S) s hn (v i) (v j)).hasDerivAt
  refine ⟨D, hD, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_⟩
  · exact (gram_derivative_hermitian (evolution S) v D s hD).neg.sub
      ((formMatrix_hermitian S.tilted (fun i => evolution S s (v i))).smul
        (by simp [IsSelfAdjoint]))
  · intro z
    obtain ⟨d, hd, he⟩ := henergy s hs (∑ i, z i • v i)
    have hqd := hasDerivAt_gram_quadratic (evolution S) v D s hD z
    have hqn : HasDerivAt
        (fun t => star z ⬝ᵥ (gram (fun i => evolution S t (v i)) *ᵥ z)) (d : ℂ) s := by
      simpa only [gram_quadratic, map_sum, map_smul] using hd.ofReal_comp
    have heq : star z ⬝ᵥ (D *ᵥ z) = (d : ℂ) := hqd.unique hqn
    have hform := formMatrix_quadratic S.tilted (fun i => evolution S s (v i))
      (fun i j => hsum hS.2.2.1 _ (hdom s hs (v i)) _ (hdom s hs (v j))) z
    rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_neg, dotProduct_smul, heq, hform,
      formPair_self_eq_real]
    simp only [smul_eq_mul]
    have hbound : 0 ≤ -d - 2 * formValue S.tilted
        (∑ i, z i • evolution S s (v i)) := by
      simp only [map_sum, map_smul] at he
      linarith
    exact_mod_cast hbound

end SFLean.Full.W.SDX018

module

public import SFLean.Full.Entropy.Definitions
public import SFLean.Full.Entropy.Vendor.TraceSpectral
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace SFLean.Full.W.ENW009

noncomputable section
open scoped BigOperators ComplexConjugate Topology
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J : Type*}

theorem inner_product_norm_sum_le (a : HilbertBasis J ℂ E) (x y : E) :
    (∑' j, ‖inner ℂ x (a j) * inner ℂ (a j) y‖) ≤ ‖x‖ * ‖y‖ := by
  have hx : HasSum (fun j => ‖inner ℂ x (a j)‖ ^ (2 : ℝ)) (‖x‖ ^ 2) := by
    simpa only [Real.rpow_two, norm_inner_symm] using basis_hasSum_norm_sq a x
  have hy : HasSum (fun j => ‖inner ℂ (a j) y‖ ^ (2 : ℝ)) (‖y‖ ^ 2) := by
    simpa only [Real.rpow_two] using basis_hasSum_norm_sq a y
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun j => norm_nonneg (inner ℂ x (a j)))
    (fun j => norm_nonneg (inner ℂ (a j) y)) hx.summable hy.summable
  simpa only [norm_mul, hx.tsum_eq, hy.tsum_eq, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] using h

theorem summable_basis_pair (a : HilbertBasis J ℂ E) (b : HilbertBasis I ℂ E)
    (U V : E →L[ℂ] E) (h : Summable (fun i => ‖U (b i)‖ * ‖V (b i)‖)) :
    Summable (fun ij : I × J =>
      inner ℂ (U (b ij.1)) (a ij.2) * inner ℂ (a ij.2) (V (b ij.1))) := by
  apply summable_norm_iff.mp
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun i => (a.summable_inner_mul_inner (U (b i)) (V (b i))).norm, ?_⟩
  exact h.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
    (fun i => inner_product_norm_sum_le a (U (b i)) (V (b i)))

theorem diagonal_product_eq (a : HilbertBasis I ℂ E) (U V : E →L[ℂ] E)
    (hU : U.IsSymmetric) (i : I) :
    diagonal a (U * V) i = (inner ℂ (U (a i)) (V (a i))).re := by
  exact congrArg Complex.re (hU (a i) (V (a i))).symm

theorem trace_basis_of_summable_norms (a : HilbertBasis J ℂ E)
    (b : HilbertBasis I ℂ E) (U V : E →L[ℂ] E)
    (hU : U.IsSymmetric) (hV : V.IsSymmetric)
    (h : Summable (fun i => ‖U (b i)‖ * ‖V (b i)‖)) :
    Summable (diagonal a (U * V)) ∧ trace a (U * V) = trace b (U * V) := by
  let K (ij : I × J) :=
    inner ℂ (U (b ij.1)) (a ij.2) * inner ℂ (a ij.2) (V (b ij.1))
  have hK : Summable K := summable_basis_pair a b U V h
  have hR : Summable (fun ij => (K ij).re) :=
    (hK.hasSum.mapL Complex.reCLM).summable
  have hr (i : I) : (∑' j, (K (i,j)).re) = diagonal b (U * V) i := by
    rw [diagonal_product_eq b U V hU]
    exact ((a.hasSum_inner_mul_inner (U (b i)) (V (b i))).mapL Complex.reCLM).tsum_eq
  have hc (j : J) : (∑' i, (K (i,j)).re) = diagonal a (U * V) j := by
    rw [diagonal_product_eq a U V hU]
    have he : (inner ℂ (U (a j)) (V (a j))).re =
        (inner ℂ (V (a j)) (U (a j))).re :=
      inner_re_symm (𝕜 := ℂ) (U (a j)) (V (a j))
    rw [he]
    have hk (i : I) : K (i,j) =
        inner ℂ (V (a j)) (b i) * inner ℂ (b i) (U (a j)) := by
      dsimp [K]
      calc
        _ = inner ℂ (b i) (U (a j)) * inner ℂ (V (a j)) (b i) :=
          congrArg₂ (fun z w : ℂ => z * w) (hU (b i) (a j)) (hV (a j) (b i)).symm
        _ = _ := mul_comm _ _
    simp_rw [hk]
    exact ((b.hasSum_inner_mul_inner (V (a j)) (U (a j))).mapL Complex.reCLM).tsum_eq
  refine ⟨?_, ?_⟩
  · simpa only [Prod.swap_prod_mk, hc] using hR.prod_symm.prod
  · have he := Summable.tsum_comm (f := fun i j => (K (i,j)).re) hR
    simpa only [trace, hc, hr] using he

end
end SFLean.Full.W.ENW009

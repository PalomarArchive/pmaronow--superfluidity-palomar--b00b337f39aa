module

public import SFLean.Full.Winding.MomentNodes
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH032

open SFLean.Full.Defs.Paths SFLean.Full.Winding

/-- Expand the second moment using the scalar coordinate product moments. -/
lemma integral_inner_sq_of_product_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Ω → R3) (hLp : MemLp W 2 μ) (c : ℝ)
    (hprod : ∀ i j : Fin 3,
      (∫ s, W s i * W s j ∂μ) = if i = j then c else 0)
    (u : R3) :
    (∫ s, inner ℝ u (W s) ^ 2 ∂μ) = c * ‖u‖ ^ 2 := by
  have hterm (i j : Fin 3) :
      Integrable (fun s => (u i * u j) * (W s i * W s j)) μ :=
    ((hLp.eval_piLp i).integrable_mul (hLp.eval_piLp j)).const_mul _
  have hexpand (w : R3) : inner ℝ u w ^ 2 =
      ∑ i, ∑ j, (u i * u j) * (w i * w j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    (∫ s, inner ℝ u (W s) ^ 2 ∂μ) =
        ∫ s, ∑ i, ∑ j, (u i * u j) * (W s i * W s j) ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall (fun s => hexpand (W s)))
    _ = ∑ i, ∑ j, (u i * u j) * (∫ s, W s i * W s j ∂μ) := by
      rw [integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp_rw [integral_const_mul]
    _ = ∑ i, u i ^ 2 * c := by
      simp_rw [hprod]
      simp [mul_ite, pow_two]
    _ = c * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Isotropic covariance and the zero mean give the directional second moment. -/
theorem DirectionalSecondMomentStatement_holds :
    SFLean.Full.Winding.DirectionalSecondMomentStatement := by
  intro N L a β hreg hsym u
  let := hreg.2.2.1
  have hLp := hreg.2.2.2.2
  have hmean (i : Fin 3) : (∫ s, winding N L s i ∂bose N L a β) = 0 := by
    rw [← eval_integral_piLp (fun j => (hLp.eval_piLp j).integrable (by norm_num)),
      hsym.2.1]
    rfl
  have hprod (i j : Fin 3) :
      (∫ s, winding N L s i * winding N L s j ∂bose N L a β) =
        if i = j then variance (bose N L a β) (fun s => winding N L s 0) else 0 := by
    have hcov := hsym.2.2 i j
    simpa only [covariance, ProbabilityTheory.covariance, hmean, sub_zero] using hcov
  exact integral_inner_sq_of_product_moments (bose N L a β) (winding N L) hLp _ hprod u

end SFLean.Full.W.PATH032

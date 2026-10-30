module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Total variance for conditionally independent pieces

Source: `04-variance.tex:132–146`, Lemma 5.5 (`eq:var-slabs`), first inequality.
The conditional moments and orthogonality are the two explicit node dependencies.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace SFLean.Variance

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The squared integral of a sum of two orthogonal L² functions. -/
lemma integral_sq_add_of_orthogonal {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : (∫ ω, f ω * g ω ∂μ) = 0) :
    (∫ ω, (f ω + g ω) ^ 2 ∂μ) =
      (∫ ω, f ω ^ 2 ∂μ) + ∫ ω, g ω ^ 2 ∂μ := by
  calc
    (∫ ω, (f ω + g ω) ^ 2 ∂μ) =
        ∫ ω, (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => by ring)
    _ = ((∫ ω, f ω ^ 2 ∂μ) + ∫ ω, g ω ^ 2 ∂μ) +
        2 * (∫ ω, f ω * g ω ∂μ) := by
      rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2)
        (g := fun ω => 2 * (f ω * g ω)) (hf.integrable_sq.add hg.integrable_sq)
        ((hf.integrable_mul hg).const_mul 2),
        integral_add (f := fun ω => f ω ^ 2) (g := fun ω => g ω ^ 2)
          hf.integrable_sq hg.integrable_sq, integral_const_mul]
    _ = _ := by rw [hfg, mul_zero, add_zero]

/-- Finite orthogonal sums have the sum of the squared integrals. -/
lemma integral_sq_sum_of_orthogonal {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ j, MemLp (f j) 2 μ)
    (horth : ∀ j k, j ≠ k → (∫ ω, f j ω * f k ω ∂μ) = 0) :
    (∫ ω, (∑ j ∈ s, f j ω) ^ 2 ∂μ) = ∑ j ∈ s, ∫ ω, f j ω ^ 2 ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hs : MemLp (fun ω => ∑ k ∈ s, f k ω) 2 μ :=
        memLp_finsetSum s (fun k _ => hf k)
      have hcross : (∫ ω, f j ω * (∑ k ∈ s, f k ω) ∂μ) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [integral_finsetSum s (f := fun k ω => f j ω * f k ω)
          (fun k _ => (hf j).integrable_mul (hf k))]
        apply Finset.sum_eq_zero
        intro k hk
        exact horth j k (fun h => hj (h.symm ▸ hk))
      simp only [Finset.sum_insert hj]
      rw [integral_sq_add_of_orthogonal (hf j) hs hcross, ih]

variable {CSpace RSpace : Type} [MeasurableSpace CSpace] [MeasurableSpace RSpace]
  {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]

/-- The centered observable is exactly the residual sum plus the remaining term. -/
lemma slab_centered_eq_residual_sum (A : SlabData Ω CSpace RSpace m E)
    (_hO : MemLp (slabObservable A) 2 A.P) (ω : Ω) :
    slabObservable A ω - (∫ ω', slabObservable A ω' ∂A.P) =
      (∑ j, pieceResidual A j ω) + residualRemainder A ω := by
  simp only [slabObservable, pieceResidual, residualRemainder, Finset.sum_sub_distrib]
  ring

/-- N12: the first inequality of Lemma 5.5 from N10 and N11. -/
theorem node_total_variance : NodeTotalVarianceStatement := by
  intro hmom horth Ω CSpace RSpace _ _ _ m E _ A hreg hL2 hpair
  classical
  obtain ⟨hO, hU, hpiece⟩ := hmom A hreg hL2
  obtain ⟨hZZ, hZU⟩ := horth A hreg hL2 hpair
  refine ⟨hO, ?_⟩
  have hZ : ∀ j, MemLp (pieceResidual A j) 2 A.P := fun j => (hpiece j).2.1
  have hsum : MemLp (fun ω => ∑ j, pieceResidual A j ω) 2 A.P :=
    memLp_finsetSum Finset.univ (fun j _ => hZ j)
  have hcross :
      (∫ ω, (∑ j, pieceResidual A j ω) * residualRemainder A ω ∂A.P) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun j _ => (hZU j).1)]
    exact Finset.sum_eq_zero (fun j _ => (hZU j).2)
  have hsum_sq : (∫ ω, (∑ j, pieceResidual A j ω) ^ 2 ∂A.P) =
      ∑ j, ∫ ω, pieceResidual A j ω ^ 2 ∂A.P :=
    integral_sq_sum_of_orthogonal Finset.univ (pieceResidual A) hZ
      (fun j k hjk => (hZZ j k hjk).2)
  have hvar : variance (slabObservable A) A.P =
      (∑ j, ∫ ω, pieceResidual A j ω ^ 2 ∂A.P) +
        ∫ ω, residualRemainder A ω ^ 2 ∂A.P := by
    rw [variance_eq_integral hO.aestronglyMeasurable.aemeasurable]
    simp_rw [slab_centered_eq_residual_sum A hO]
    rw [integral_sq_add_of_orthogonal hsum hU hcross, hsum_sq]
  have hnorm : (∑ j, ∫ ω, pieceResidual A j ω ^ 2 ∂A.P) =
      ∑ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j) := by
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨_, _, _, _, _, _, hnorm, _⟩ := hpiece j
    exact hnorm
  rw [hvar, hnorm]
  exact le_add_of_nonneg_right (integral_nonneg (fun ω => sq_nonneg _))

end SFLean.Variance

module

public import SFLean.W.RESID213.FormParseval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID213
open SFLean.Full.Thermal.Energy

theorem state_diagonal_hasSum {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) (x : Scalar g j) :
    HasSum (fun i => σ.weight i * ‖inner ℂ x (σ.vector i).1‖ ^ 2)
      (statePair σ x x).re := by
  have hspec : spectralStateValid σ :=
    ⟨hσ.1, hσ.2.1, fun i hi => (hσ.2.2.1 i hi).2, hσ.2.2.2⟩
  rw [← THX002.stateOperator_pair hspec, THX002.stateOperator]
  exact THW009.weightedRank_diagonal_hasSum _ _ (THX002.stateOperator_summable hspec) x

theorem state_spectral_energy_hasSum {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    {σ : State g j} (hσ : stateValid r univ σ) (hK : finiteKinetic σ) :
    HasSum (fun k => e k * (statePair σ (v k).1 (v k).1).re) (stateKinetic σ) := by
  let f : ℕ × ℕ → ℝ := fun z =>
    σ.weight z.1 * (e z.2 * ‖inner ℂ (v z.2).1 (σ.vector z.1).1‖ ^ 2)
  have hrow (i : ℕ) : HasSum (fun k => f (i, k))
      (σ.weight i * kinetic (σ.vector i)) := by
    by_cases hi : 0 < σ.weight i
    · exact (spectral_form_hasSum hv he hc (σ.vector i) (hσ.2.2.1 i hi).1).mul_left _
    · have hz := le_antisymm (le_of_not_gt hi) (hσ.1 i)
      simp only [f, hz, zero_mul]
      exact hasSum_zero
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (hσ.1 z.1)
      (mul_nonneg (eigen_energy_nonneg hv he z.2) (sq_nonneg _)))).mpr
    refine ⟨fun i => (hrow i).summable, ?_⟩
    exact hK.congr (fun i => (hrow i).tsum_eq.symm)
  have hsum : (∑' k, ∑' i, f (i, k)) = stateKinetic σ := by
    rw [hf.tsum_comm]
    simp only [(hrow _).tsum_eq, stateKinetic]
  have hdiag (k : ℕ) : (∑' i, f (i, k)) =
      e k * (statePair σ (v k).1 (v k).1).re := by
    rw [← (state_diagonal_hasSum hσ (v k).1).tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [f]
    ring
  have h : HasSum (fun k => ∑' i, f (i, k)) (stateKinetic σ) :=
    hsum ▸ hf.prod_symm.prod.hasSum
  exact h.congr_fun (fun k => (hdiag k).symm)

end SFLean.Full.W.RESID213

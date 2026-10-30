module

public import SFLean.W.THX002.StateEntropy

@[expose] public section

noncomputable section

open InnerProductSpace
open scoped BigOperators Topology ComplexOrder InnerProductSpace

namespace SFLean.Full.W.ACAL36
open SFLean.Full.Thermal.Energy

theorem positiveOperator_squareRoot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hp : 0 ≤ A) :
    ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A :=
  ⟨CFC.sqrt A, ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _),
    CFC.sqrt_mul_sqrt_self _ hp⟩

theorem state_positive_squareRoot {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    ∃ A B : Scalar g j →L[ℂ] Scalar g j,
      B.IsPositive ∧ B.comp B = A ∧
      ∀ u v, inner ℂ u (A v) = statePair σ u v := by
  have hp : 0 ≤ THX002.stateOperator σ :=
    THW009.weightedRank_positive _ _ hσ.1
  obtain ⟨B, hB, hsq⟩ := positiveOperator_squareRoot _ hp
  exact ⟨THX002.stateOperator σ, B, hB, hsq, THX002.stateOperator_pair hσ⟩

def rootState {g : Geometry} {j : ℕ} (σ : State g j) : State g j :=
  ⟨fun k => Real.sqrt (σ.weight k), σ.vector⟩

def rootOperator {g : Geometry} {j : ℕ} (σ : State g j) :
    Scalar g j →L[ℂ] Scalar g j := THX002.stateOperator (rootState σ)

theorem rootState_norm {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (k : ℕ) (hk : 0 < (rootState σ).weight k) :
    ‖((rootState σ).vector k).1‖ = 1 :=
  hσ.2.2.1 k (Real.sqrt_pos.mp hk)

theorem rootOperator_summable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k))) :
    Summable (THW009.weightedRank (rootState σ).weight
      (fun k => ((rootState σ).vector k).1)) :=
  THW009.weightedRank_summable _ _ (fun _ => Real.sqrt_nonneg _) hs (rootState_norm hσ)

theorem rootOperator_positive {g : Geometry} {j : ℕ} (σ : State g j) :
    (rootOperator σ).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp
    (THW009.weightedRank_positive _ _ (fun k => Real.sqrt_nonneg (σ.weight k)))

theorem rootOperator_pair {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k)))
    (u v : Scalar g j) :
    inner ℂ u (rootOperator σ v) = statePair (rootState σ) u v :=
  THW009.weightedRank_pair _ _ (rootOperator_summable hσ hs) u v

theorem rootOperator_eigenvector {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k)))
    {k : ℕ} (hk : 0 < σ.weight k) :
    rootOperator σ (σ.vector k).1 = (Real.sqrt (σ.weight k) : ℂ) • (σ.vector k).1 := by
  apply (hasSum_apply (rootOperator_summable hσ hs).hasSum (σ.vector k).1).unique
  convert hasSum_ite_eq k ((Real.sqrt (σ.weight k) : ℂ) • (σ.vector k).1) using 1
  funext l
  by_cases hlk : l = k
  · subst l
    simp only [THW009.weightedRank, smul_apply, rankOne_apply]
    simp [rootState, inner_self_eq_norm_sq_to_K, hσ.2.2.1 k hk]
  · by_cases hl : σ.weight l = 0
    · simp [THW009.weightedRank, rootState, hl, hlk]
    · have hpos : 0 < σ.weight l := lt_of_le_of_ne (hσ.1 l) (Ne.symm hl)
      simp only [THW009.weightedRank, smul_apply, rankOne_apply]
      simp [rootState, hlk, hσ.2.2.2 l k hpos hk hlk]

theorem rootOperator_square {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k))) :
    (rootOperator σ).comp (rootOperator σ) = THX002.stateOperator σ := by
  apply ContinuousLinearMap.ext
  intro v
  have hroot := (hasSum_apply (rootOperator_summable hσ hs).hasSum v).mapL
    (rootOperator σ)
  have hstate := hasSum_apply (THX002.stateOperator_summable hσ).hasSum v
  change rootOperator σ (rootOperator σ v) = THX002.stateOperator σ v
  apply HasSum.unique _ hstate
  convert hroot using 1
  · funext k
    by_cases hk : σ.weight k = 0
    · simp [THW009.weightedRank, rootState, hk]
    · have hpos : 0 < σ.weight k := lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)
      have hsq : (Real.sqrt (σ.weight k) : ℂ) * (Real.sqrt (σ.weight k) : ℂ) =
          (σ.weight k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hσ.1 k)
      simp only [THW009.weightedRank, rootState, smul_apply, rankOne_apply,
        map_smul, rootOperator_eigenvector hσ hs hpos, smul_smul]
      congr 1
      rw [mul_right_comm (Real.sqrt (σ.weight k) : ℂ), hsq]
  · rfl

end SFLean.Full.W.ACAL36

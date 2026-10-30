module

public import SFLean.W.RESID02.RankTrace
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THW019.FormLinearity
public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THX002.StateEntropy

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID02

open SFLean.Full.Thermal.Energy

abbrev FormHilbert (g : Geometry) (r : ℝ) (j : ℕ) :=
  THW020.hilbertDomain (THW019.formSubmodule g r j univ true)

theorem formHilbert_closed (g : Geometry) (r : ℝ) (j : ℕ) :
    IsClosed (FormHilbert g r j : Set (THW020.HilbertJet g j)) :=
  (formDomain_closed g r j univ true).preimage (THW020.hilbertJetEquiv g j).continuous

def stateLift {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (k : ℕ) : FormHilbert g r j :=
  if hk : 0 < σ.weight k then
    ⟨(THW020.hilbertJetEquiv g j).symm (σ.vector k), by
      change THW020.hilbertJetEquiv g j
        ((THW020.hilbertJetEquiv g j).symm (σ.vector k)) ∈ formDomain g r j univ true
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hσ.2.2.1 k hk).1⟩
  else 0

theorem stateLift_jet {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) {k : ℕ} (hk : 0 < σ.weight k) :
    THW020.hilbertJetEquiv g j (stateLift hσ k) = σ.vector k := by
  simp only [stateLift, dite_eq_left hk, ContinuousLinearEquiv.apply_symm_apply]

theorem stateLift_norm_weight {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (k : ℕ) :
    σ.weight k * ‖stateLift hσ k‖ ^ 2 = σ.weight k + σ.weight k * kinetic (σ.vector k) := by
  by_cases hk : 0 < σ.weight k
  · rw [← Submodule.norm_coe, THW020.hilbertJet_norm_sq, stateLift_jet hσ hk,
      (hσ.2.2.1 k hk).2]
    ring
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp only [hz, zero_mul, zero_add]

theorem stateLift_summable {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    Summable (fun k => σ.weight k * ‖stateLift hσ k‖ ^ 2) := by
  simpa only [stateLift_norm_weight] using hσ.2.1.summable.add hk

theorem stateLift_scalar_weight {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (x : Scalar g j) (k : ℕ) :
    σ.weight k * ‖inner ℂ x (THW020.scalarEmbedding
      (THW019.formSubmodule g r j univ true) (stateLift hσ k))‖ ^ 2 =
      σ.weight k * ‖inner ℂ x (σ.vector k).1‖ ^ 2 := by
  by_cases hk : 0 < σ.weight k
  · rw [THW020.scalarEmbedding_eq, stateLift_jet hσ hk]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp only [hz, zero_mul]

def formDirection (g : Geometry) (r : ℝ) (j : ℕ) (p : Direction j) :
    FormHilbert g r j →L[ℂ] Scalar g j :=
  (PiLp.proj _ _ (some p)).comp (FormHilbert g r j).subtypeL

theorem stateLift_direction_weight {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (p : Direction j) (k : ℕ) :
    σ.weight k * ‖formDirection g r j p (stateLift hσ k)‖ ^ 2 =
      σ.weight k * ‖(σ.vector k).2 p‖ ^ 2 := by
  by_cases hk : 0 < σ.weight k
  · change σ.weight k * ‖(THW020.hilbertJetEquiv g j (stateLift hσ k)).2 p‖ ^ 2 = _
    rw [stateLift_jet hσ hk]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp only [hz, zero_mul]

theorem scalarEmbedding_injective (g : Geometry) (r : ℝ) (j : ℕ)
    (hg : geometryValid g) :
    Function.Injective (THW020.scalarEmbedding (THW019.formSubmodule g r j univ true)) := by
  intro u v huv
  apply Subtype.ext
  apply (THW020.hilbertJetEquiv g j).injective
  exact THW021.ScalarInjectivityStatement_holds g hg r j univ true _ _ u.property v.property huv

theorem tsum_finset_ite (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑' k, if k ∈ s then f k else 0) = ∑ k ∈ s, f k := by
  classical
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [hk])]
  exact Finset.sum_congr rfl (fun k hk => by simp [hk])

set_option maxHeartbeats 1600000 in
theorem finite_kinetic_le_of_pair_order {g : Geometry} (hg : geometryValid g)
    {r : ℝ} {j : ℕ} {ρ τ : State g j}
    (hρ : stateValid r univ ρ) (hk : finiteKinetic ρ) (hτ : stateValid r univ τ)
    (c : ℝ)
    (horder : ∀ x : Scalar g j, (statePair τ x x).re ≤ c * (statePair ρ x x).re)
    (s : Finset ℕ) :
    (∑ k ∈ s, τ.weight k * kinetic (τ.vector k)) ≤ c * stateKinetic ρ := by
  classical
  let : IsClosed (FormHilbert g r j : Set (THW020.HilbertJet g j)) :=
    formHilbert_closed g r j
  let : CompleteSpace (FormHilbert g r j) := IsClosed.completeSpace_coe
  let J := THW020.scalarEmbedding (THW019.formSubmodule g r j univ true)
  let q : ℕ → ℝ := fun k => if k ∈ s then τ.weight k else 0
  have hq (k : ℕ) : 0 ≤ q k := by
    dsimp [q]
    split_ifs
    · exact hτ.1 k
    · exact le_rfl
  have hqs : Summable (fun k => q k * ‖stateLift hτ k‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := s)
    intro k hk
    simp [q, hk]
  have hsρ : spectralStateValid ρ :=
    ⟨hρ.1, hρ.2.1, fun k hk => (hρ.2.2.1 k hk).2, hρ.2.2.2⟩
  have hsτ : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun k hk => (hτ.2.2.1 k hk).2, hτ.2.2.2⟩
  have hd (x : Scalar g j) :
      (inner ℂ (J.adjoint x) ((∑' k, THW009.weightedRank q (stateLift hτ) k)
        (J.adjoint x))).re ≤
      c * (inner ℂ (J.adjoint x)
        ((∑' k, THW009.weightedRank ρ.weight (stateLift hρ) k) (J.adjoint x))).re := by
    rw [← (THW009.weightedRank_diagonal_hasSum q (stateLift hτ)
      (rank_summable q _ hq hqs) (J.adjoint x)).tsum_eq,
      ← (THW009.weightedRank_diagonal_hasSum ρ.weight (stateLift hρ)
        (rank_summable ρ.weight _ hρ.1 (stateLift_summable hρ hk)) (J.adjoint x)).tsum_eq]
    have heρ : (∑' k, ρ.weight k * ‖inner ℂ (J.adjoint x) (stateLift hρ k)‖ ^ 2) =
        (statePair ρ x x).re := by
      rw [← THX002.stateOperator_pair hsρ, THX002.stateOperator]
      rw [← (THW009.weightedRank_diagonal_hasSum ρ.weight (fun k => (ρ.vector k).1)
        (THX002.stateOperator_summable hsρ) x).tsum_eq]
      apply tsum_congr
      intro k
      rw [J.adjoint_inner_left]
      exact stateLift_scalar_weight hρ x k
    rw [heρ]
    apply le_trans ?_ (horder x)
    rw [← THX002.stateOperator_pair hsτ, THX002.stateOperator,
      ← (THW009.weightedRank_diagonal_hasSum τ.weight (fun k => (τ.vector k).1)
        (THX002.stateOperator_summable hsτ) x).tsum_eq]
    have heq : (fun k => q k * ‖inner ℂ (J.adjoint x) (stateLift hτ k)‖ ^ 2) =
        fun k => if k ∈ s then τ.weight k * ‖inner ℂ x (τ.vector k).1‖ ^ 2 else 0 := by
      funext k
      rw [J.adjoint_inner_left]
      by_cases hks : k ∈ s
      · simp only [q, ite_eq_left hks]
        exact stateLift_scalar_weight hτ x k
      · simp [q, hks]
    rw [heq, tsum_finset_ite]
    exact (THW009.weightedRank_diagonal_hasSum τ.weight (fun k => (τ.vector k).1)
      (THX002.stateOperator_summable hsτ) x).summable.sum_le_tsum s
        (fun k _ => mul_nonneg (hτ.1 k) (sq_nonneg _))
  have hdir (p : Direction j) :
      (∑ k ∈ s, τ.weight k * ‖(τ.vector k).2 p‖ ^ 2) ≤
        c * ∑' k, ρ.weight k * ‖(ρ.vector k).2 p‖ ^ 2 := by
    have h := image_energy_mono J (scalarEmbedding_injective g r j hg)
      (formDirection g r j p) ρ.weight q (stateLift hρ) (stateLift hτ)
      hρ.1 hq (stateLift_summable hρ hk) hqs c hd
    have heq : (fun k => q k * ‖formDirection g r j p (stateLift hτ k)‖ ^ 2) =
        fun k => if k ∈ s then τ.weight k * ‖(τ.vector k).2 p‖ ^ 2 else 0 := by
      funext k
      by_cases hks : k ∈ s
      · simp only [q, ite_eq_left hks]
        exact stateLift_direction_weight hτ p k
      · simp [q, hks]
    simpa only [heq, tsum_finset_ite, stateLift_direction_weight] using h
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hdir p)
  have hsd (p : Direction j) : Summable (fun k => ρ.weight k * ‖(ρ.vector k).2 p‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hρ.1 k) (sq_nonneg _)) ?_ hk
    intro k
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun p _ => sq_nonneg ‖(ρ.vector k).2 p‖) (Finset.mem_univ p)) (hρ.1 k)
  calc
    _ = ∑ p : Direction j, ∑ k ∈ s, τ.weight k * ‖(τ.vector k).2 p‖ ^ 2 := by
      simp_rw [kinetic, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ p : Direction j, c * ∑' k, ρ.weight k * ‖(ρ.vector k).2 p‖ ^ 2 := hsum
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [stateKinetic, kinetic, Finset.mul_sum]
      exact (Summable.tsum_finsetSum (fun p _ => hsd p)).symm

end SFLean.Full.W.RESID02

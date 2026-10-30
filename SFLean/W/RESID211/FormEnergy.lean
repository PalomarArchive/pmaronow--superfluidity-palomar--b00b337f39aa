module

public import SFLean.W.DEDUP17.KernelInvariance

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID211
open SFLean.Full.Thermal.Energy

theorem weighted_mass_eq_of_operator_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (w a : ℕ → ℝ) (v z : ℕ → H)
    (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable (fun n => w n * ‖v n‖ ^ 2))
    (ht : Summable (fun n => a n * ‖z n‖ ^ 2))
    (he : (∑' n, THW009.weightedRank w v n) = ∑' n, THW009.weightedRank a z n) :
    (∑' n, w n * ‖v n‖ ^ 2) = ∑' n, a n * ‖z n‖ ^ 2 := by
  let b := OAI.HardSphere.Density.basis H
  have hm := (DEDUP17.weightedRank_trace_mass w v hw
    (DEDUP17.weightedRank_summable_of_energy w v hw hs) b).symm.trans
    ((congrArg (fun A : H →L[ℂ] H =>
      ∑' i, ENNReal.ofReal (inner ℂ (b i) (A (b i))).re) he).trans
      (DEDUP17.weightedRank_trace_mass a z ha
        (DEDUP17.weightedRank_summable_of_energy a z ha ht) b))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _)) hs,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (ha n) (sq_nonneg _)) ht] at hm
  have hreal := congrArg ENNReal.toReal hm
  simpa only [ENNReal.toReal_ofReal
    (tsum_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _))),
    ENNReal.toReal_ofReal
      (tsum_nonneg (fun n => mul_nonneg (ha n) (sq_nonneg _)))] using hreal

def ensembleLift {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    (ρ : State g j)
    (hd : ∀ n, 0 < ρ.weight n → ρ.vector n ∈ formDomain g r j O true)
    (n : ℕ) : DEDUP17.formSpace g r j O :=
  if hn : 0 < ρ.weight n then
    ⟨(THW020.hilbertJetEquiv g j).symm (ρ.vector n), by
      change THW020.hilbertJetEquiv g j
        ((THW020.hilbertJetEquiv g j).symm (ρ.vector n)) ∈ formDomain g r j O true
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hd n hn⟩
  else 0

theorem ensembleLift_scalar {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {ρ : State g j}
    (hd : ∀ n, 0 < ρ.weight n → ρ.vector n ∈ formDomain g r j O true)
    (n : ℕ) (hn : 0 < ρ.weight n) :
    DEDUP17.formScalar g r j O (ensembleLift ρ hd n) = (ρ.vector n).1 := by
  simp only [ensembleLift, dite_eq_left hn]
  change (THW020.hilbertJetEquiv g j
    ((THW020.hilbertJetEquiv g j).symm (ρ.vector n))).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem ensembleLift_mass {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {ρ : State g j} (hw : ∀ n, 0 ≤ ρ.weight n)
    (hd : ∀ n, 0 < ρ.weight n → ρ.vector n ∈ formDomain g r j O true) (n : ℕ) :
    ρ.weight n * ‖ensembleLift ρ hd n‖ ^ 2 =
      ρ.weight n * ‖(ρ.vector n).1‖ ^ 2 + ρ.weight n * kinetic (ρ.vector n) := by
  by_cases hn : 0 < ρ.weight n
  · simp only [ensembleLift, dite_eq_left hn]
    change ρ.weight n * ‖(THW020.hilbertJetEquiv g j).symm (ρ.vector n)‖ ^ 2 = _
    rw [THW020.hilbertJet_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
    ring
  · have hz := le_antisymm (le_of_not_gt hn) (hw n)
    simp [hz]

theorem ensembleLift_summable {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {ρ : State g j} (hw : ∀ n, 0 ≤ ρ.weight n)
    (hd : ∀ n, 0 < ρ.weight n → ρ.vector n ∈ formDomain g r j O true)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2))
    (hk : finiteKinetic ρ) :
    Summable (fun n => ρ.weight n * ‖ensembleLift ρ hd n‖ ^ 2) := by
  simp_rw [ensembleLift_mass hw hd]
  exact hm.add hk

theorem ensembleLift_pair {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {ρ : State g j} (hw : ∀ n, 0 ≤ ρ.weight n)
    (hd : ∀ n, 0 < ρ.weight n → ρ.vector n ∈ formDomain g r j O true)
    [CompleteSpace (DEDUP17.formSpace g r j O)]
    (hs : Summable (THW009.weightedRank ρ.weight (ensembleLift ρ hd)))
    (u v : Scalar g j) :
    inner ℂ ((DEDUP17.formScalar g r j O).adjoint u)
      ((∑' n, THW009.weightedRank ρ.weight (ensembleLift ρ hd) n)
        ((DEDUP17.formScalar g r j O).adjoint v)) = statePair ρ u v := by
  rw [THW009.weightedRank_pair ρ.weight (ensembleLift ρ hd) hs]
  apply tsum_congr
  intro n
  by_cases hn : 0 < ρ.weight n
  · simp only [ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, ensembleLift_scalar hd n hn]
  · have hz := le_antisymm (le_of_not_gt hn) (hw n)
    simp [hz]

theorem ensembleKinetic_eq_of_statePair_eq {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {σ ρ : State g j}
    (hwσ : ∀ n, 0 ≤ σ.weight n) (hwρ : ∀ n, 0 ≤ ρ.weight n)
    (hdσ : ∀ n, 0 < σ.weight n → σ.vector n ∈ formDomain g r j O true)
    (hdρ : ∀ n, 0 < ρ.weight n → ρ.vector n ∈ formDomain g r j O true)
    (hmσ : Summable (fun n => σ.weight n * ‖(σ.vector n).1‖ ^ 2))
    (hmρ : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2))
    (hkσ : finiteKinetic σ) (hkρ : finiteKinetic ρ)
    (he : ∀ u v, statePair σ u v = statePair ρ u v) :
    stateKinetic σ = stateKinetic ρ := by
  let : IsClosed (DEDUP17.formSpace g r j O : Set (THW020.HilbertJet g j)) :=
    DEDUP17.formSpace_closed g r j O
  let : CompleteSpace (DEDUP17.formSpace g r j O) := IsClosed.completeSpace_coe
  have hscalar :
      (∑' n, THW009.weightedRank σ.weight (fun n => (σ.vector n).1) n) =
        ∑' n, THW009.weightedRank ρ.weight (fun n => (ρ.vector n).1) n := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [THW009.weightedRank_pair σ.weight _
      (DEDUP17.weightedRank_summable_of_energy _ _ hwσ hmσ),
      THW009.weightedRank_pair ρ.weight _
        (DEDUP17.weightedRank_summable_of_energy _ _ hwρ hmρ)]
    exact he u v
  have hmass := weighted_mass_eq_of_operator_eq σ.weight ρ.weight
    (fun n => (σ.vector n).1) (fun n => (ρ.vector n).1) hwσ hwρ hmσ hmρ hscalar
  have hsσ := ensembleLift_summable hwσ hdσ hmσ hkσ
  have hsρ := ensembleLift_summable hwρ hdρ hmρ hkρ
  have hpairσ := ensembleLift_pair hwσ hdσ
    (DEDUP17.weightedRank_summable_of_energy _ _ hwσ hsσ)
  have hpairρ := ensembleLift_pair hwρ hdρ
    (DEDUP17.weightedRank_summable_of_energy _ _ hwρ hsρ)
  have hform := DEDUP17.symmetric_eq_of_compression (DEDUP17.formScalar g r j O)
    (DEDUP17.formScalar_injective g r j O)
    (∑' n, THW009.weightedRank σ.weight (ensembleLift σ hdσ) n)
    (∑' n, THW009.weightedRank ρ.weight (ensembleLift ρ hdρ) n)
    (DEDUP17.weightedRank_isSymmetric _ _ hwσ)
    (DEDUP17.weightedRank_isSymmetric _ _ hwρ)
    (fun u v => (hpairσ u v).trans ((he u v).trans (hpairρ u v).symm))
  have htotal := weighted_mass_eq_of_operator_eq σ.weight ρ.weight
    (ensembleLift σ hdσ) (ensembleLift ρ hdρ) hwσ hwρ hsσ hsρ hform
  simp_rw [ensembleLift_mass hwσ hdσ, ensembleLift_mass hwρ hdρ] at htotal
  rw [hmσ.tsum_add hkσ, hmρ.tsum_add hkρ, hmass] at htotal
  exact add_left_cancel htotal

end SFLean.Full.W.RESID211

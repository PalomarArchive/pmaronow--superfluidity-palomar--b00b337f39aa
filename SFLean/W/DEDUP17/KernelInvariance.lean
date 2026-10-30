module

public import SFLean.W.DEDUP17.Covariance
public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THW019.FormLinearity
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THX002.KernelPair
public import SFLean.W.ACAL06.MultiplierLaw

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP17
open SFLean.Full.Thermal.Energy

def formSpace (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) :
    Submodule ℂ (THW020.HilbertJet g j) :=
  THW020.hilbertDomain (THW019.formSubmodule g r j O true)

theorem formSpace_closed (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) :
    IsClosed (formSpace g r j O : Set (THW020.HilbertJet g j)) :=
  (formDomain_closed g r j O true).preimage (THW020.hilbertJetEquiv g j).continuous

def formScalar (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) :
    formSpace g r j O →L[ℂ] Scalar g j :=
  THW020.scalarEmbedding (THW019.formSubmodule g r j O true)

theorem formScalar_injective (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) :
    Function.Injective (formScalar g r j O) := by
  intro u v he
  change (THW020.hilbertJetEquiv g j (u : THW020.HilbertJet g j)).1 =
    (THW020.hilbertJetEquiv g j (v : THW020.HilbertJet g j)).1 at he
  apply Subtype.ext
  apply (THW020.hilbertJetEquiv g j).injective
  apply Prod.ext he
  have hz := THW021.form_derivative_zero_of_scalar_zero g r j O true
    (THW020.hilbertJetEquiv g j (u - v))
    ((THW019.formSubmodule g r j O true).sub_mem u.property v.property)
    (by simpa only [map_sub, Prod.fst_sub, sub_eq_zero] using he)
  simpa only [map_sub, Prod.snd_sub, sub_eq_zero] using hz

def formVector {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    (σ : State g j) (hσ : stateValid r O σ) (n : ℕ) : formSpace g r j O :=
  if hn : 0 < σ.weight n then
    ⟨(THW020.hilbertJetEquiv g j).symm (σ.vector n), by
      change THW020.hilbertJetEquiv g j
        ((THW020.hilbertJetEquiv g j).symm (σ.vector n)) ∈ formDomain g r j O true
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hσ.2.2.1 n hn).1⟩
  else 0

theorem formVector_scalar {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (n : ℕ) (hn : 0 < σ.weight n) :
    formScalar g r j O (formVector σ hσ n) = (σ.vector n).1 := by
  simp only [formVector, dite_eq_left hn]
  change (THW020.hilbertJetEquiv g j
    ((THW020.hilbertJetEquiv g j).symm (σ.vector n))).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem formVector_mass {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (n : ℕ) :
    σ.weight n * ‖formVector σ hσ n‖ ^ 2 =
      σ.weight n + σ.weight n * kinetic (σ.vector n) := by
  by_cases hn : 0 < σ.weight n
  · simp only [formVector, dite_eq_left hn]
    change σ.weight n * ‖(THW020.hilbertJetEquiv g j).symm (σ.vector n)‖ ^ 2 = _
    rw [THW020.hilbertJet_norm_sq, ContinuousLinearEquiv.apply_symm_apply,
      (hσ.2.2.1 n hn).2]
    ring
  · have hz := le_antisymm (le_of_not_gt hn) (hσ.1 n)
    simp [hz]

theorem formVector_energy_summable {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (hk : finiteKinetic σ) :
    Summable (fun n => σ.weight n * ‖formVector σ hσ n‖ ^ 2) := by
  simp_rw [formVector_mass hσ]
  exact hσ.2.1.summable.add hk

theorem formVector_energy_sum {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (hk : finiteKinetic σ) :
    (∑' n, σ.weight n * ‖formVector σ hσ n‖ ^ 2) = 1 + stateKinetic σ := by
  simp_rw [formVector_mass hσ]
  rw [hσ.2.1.summable.tsum_add hk, hσ.2.1.tsum_eq]
  rfl

theorem stateKinetic_eq_of_statePair_eq {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ ρ : State g j} (hσ : stateValid r O σ) (hρ : stateValid r O ρ)
    (hkσ : finiteKinetic σ) (hkρ : finiteKinetic ρ)
    (he : ∀ u v, statePair σ u v = statePair ρ u v) :
    stateKinetic σ = stateKinetic ρ := by
  let : IsClosed (formSpace g r j O : Set (THW020.HilbertJet g j)) :=
    formSpace_closed g r j O
  let : CompleteSpace (formSpace g r j O) := IsClosed.completeSpace_coe
  let I := formScalar g r j O
  let v := formVector σ hσ
  let z := formVector ρ hρ
  have hs := weightedRank_summable_of_energy σ.weight v hσ.1
    (formVector_energy_summable hσ hkσ)
  have ht := weightedRank_summable_of_energy ρ.weight z hρ.1
    (formVector_energy_summable hρ hkρ)
  have hpair (τ : State g j) (hτ : stateValid r O τ)
      (hsτ : Summable (THW009.weightedRank τ.weight (formVector τ hτ)))
      (u w : Scalar g j) :
      inner ℂ (I.adjoint u)
        ((∑' n, THW009.weightedRank τ.weight (formVector τ hτ) n) (I.adjoint w)) =
        statePair τ u w := by
    rw [THW009.weightedRank_pair τ.weight (formVector τ hτ) hsτ]
    apply tsum_congr
    intro n
    by_cases hn : 0 < τ.weight n
    · simp only [ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right, I, formVector_scalar hτ n hn]
    · have hz := le_antisymm (le_of_not_gt hn) (hτ.1 n)
      simp [hz]
  have hcov := symmetric_eq_of_compression I (formScalar_injective g r j O)
    (∑' n, THW009.weightedRank σ.weight v n)
    (∑' n, THW009.weightedRank ρ.weight z n)
    (weightedRank_isSymmetric σ.weight v hσ.1)
    (weightedRank_isSymmetric ρ.weight z hρ.1)
    (fun u w => (hpair σ hσ hs u w).trans ((he u w).trans (hpair ρ hρ ht u w).symm))
  let b := OAI.HardSphere.Density.basis (formSpace g r j O)
  have hm := (weightedRank_trace_mass σ.weight v hσ.1 hs b).symm.trans
    ((congrArg (fun A : formSpace g r j O →L[ℂ] formSpace g r j O =>
      ∑' i, ENNReal.ofReal (inner ℂ (b i) (A (b i))).re) hcov).trans
      (weightedRank_trace_mass ρ.weight z hρ.1 ht b))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hσ.1 n) (sq_nonneg _))
      (formVector_energy_summable hσ hkσ),
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hρ.1 n) (sq_nonneg _))
      (formVector_energy_summable hρ hkρ),
    formVector_energy_sum hσ hkσ, formVector_energy_sum hρ hkρ] at hm
  have hnσ : 0 ≤ stateKinetic σ := tsum_nonneg fun n =>
    mul_nonneg (hσ.1 n) (kinetic_nonneg _)
  have hnρ : 0 ≤ stateKinetic ρ := tsum_nonneg fun n =>
    mul_nonneg (hρ.1 n) (kinetic_nonneg _)
  have hreal := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hreal
  exact add_left_cancel hreal

theorem stateKinetic_eq_of_kernel_eq {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ ρ : State g j} (hσ : stateValid r O σ) (hρ : stateValid r O ρ)
    (hkσ : finiteKinetic σ) (hkρ : finiteKinetic ρ)
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = stateKernel ρ X Y) :
    stateKinetic σ = stateKinetic ρ :=
  stateKinetic_eq_of_statePair_eq hσ hρ hkσ hkρ
    (THX002.statePair_eq_of_kernel_eq (ACAL06.spectralValid_of_valid hσ)
      (ACAL06.spectralValid_of_valid hρ) he)

theorem positionLaw_eq_of_kernel_eq {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = stateKernel ρ X Y) :
    positionLaw σ = positionLaw ρ := by
  have hq : MemLp (fun _ : Config j => ((1 : ℝ) : ℂ)) ∞ (configLaw g j) :=
    memLp_top_const _
  have h := ACAL06.positionLaw_of_kernel_multiplier hσ hρ (fun _ => 1)
    measurable_const hq (by simpa only [Complex.ofReal_one, one_mul, mul_one] using he)
  simp only [one_pow, ENNReal.ofReal_one] at h
  change positionLaw σ = (positionLaw ρ).withDensity 1 at h
  simpa only [withDensity_one] using h

end SFLean.Full.W.DEDUP17

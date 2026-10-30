module

public import SFLean.W.DEDUP17.KernelInvariance
public import SFLean.W.THX006.Covariance
public import SFLean.W.THX006.JetReconstruction

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy

theorem covariance_trace_eq_of_compression
    {Ω H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : Measure Ω} {v : Ω → H} (hv : MemLp v 2 μ)
    (I : H →L[ℂ] K) (hI : Function.Injective I)
    (w : ℕ → ℝ) (z : ℕ → H) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * ‖z n‖ ^ 2))
    (he : ∀ u t, inner ℂ (I.adjoint u)
      (THX006.covariance μ v (I.adjoint t)) =
        inner ℂ (I.adjoint u)
          ((∑' n, THW009.weightedRank w z n) (I.adjoint t))) :
    (∫ x, ‖v x‖ ^ 2 ∂μ) = ∑' n, w n * ‖z n‖ ^ 2 := by
  have h₂ := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hr := DEDUP17.weightedRank_summable_of_energy w z hw hs
  have hc := DEDUP17.symmetric_eq_of_compression I hI
    (THX006.covariance μ v) (∑' n, THW009.weightedRank w z n)
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (THX006.covariance_positive hv.aestronglyMeasurable h₂)).isSymmetric
    (DEDUP17.weightedRank_isSymmetric w z hw) he
  let b := OAI.HardSphere.Density.basis H
  let := THX006.hilbertBasis_index_countable b
  have ht := THX006.covariance_trace b hv.aestronglyMeasurable h₂
  have hm := DEDUP17.weightedRank_trace_mass w z hw hr b
  rw [← hc, ← ENNReal.ofReal_tsum_of_nonneg
    (fun i => by
      rw [THX006.covariance_diagonal hv.aestronglyMeasurable h₂,
        Complex.ofReal_re]
      exact integral_nonneg fun _ => sq_nonneg _) ht.summable,
    ht.tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (hw n) (sq_nonneg _)) hs] at hm
  have htoreal := congrArg ENNReal.toReal hm
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (hw n) (sq_nonneg _))]
    using htoreal

theorem kinetic_integrable_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {g : Geometry} {j : ℕ} {μ : Measure Ω} {v : Ω → Jet g j}
    (hv : MemLp v 2 μ) : Integrable (fun x => kinetic (v x)) μ :=
  integrable_finsetSum _ fun p _ =>
    (memLp_two_iff_integrable_sq_norm (hv.snd.eval p).aestronglyMeasurable).mp
      (hv.snd.eval p)

theorem integral_kinetic_eq_of_scalar_mass_zero
    {Ω : Type*} [MeasurableSpace Ω] {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {μ : Measure Ω} {v : Ω → Jet g j}
    (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r j O true)
    (hmass : (∫ x, ‖(v x).1‖ ^ 2 ∂μ) = 0) :
    (∫ x, kinetic (v x) ∂μ) = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst)).mp hmass
  apply integral_eq_zero_of_ae
  filter_upwards [hform, hz] with x hx hzero
  have hs : (v x).1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hd := THW021.form_derivative_zero_of_scalar_zero g r j O true (v x) hx hs
  simp [kinetic, hd]

set_option maxHeartbeats 1500000 in
theorem integral_kinetic_eq_weight_mul
    {Ω : Type*} [MeasurableSpace Ω] {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {μ : Measure Ω} {v : Ω → Jet g j}
    (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r j O true)
    {τ : State g j} (hτ : stateValid r O τ) (hk : finiteKinetic τ)
    {c : ℝ} (hc : 0 ≤ c) (hmass : (∫ x, ‖(v x).1‖ ^ 2 ∂μ) = c)
    (hpair : ∀ u t : Scalar g j,
      (∫ x, inner ℂ u (v x).1 * inner ℂ (v x).1 t ∂μ) =
        (c : ℂ) * statePair τ u t) :
    (∫ x, kinetic (v x) ∂μ) = c * stateKinetic τ := by
  let := THW008.configLaw_sigmaFinite g j
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : IsSeparable (configLaw g j) := inferInstance
  let : SecondCountableTopology (Scalar g j) := inferInstance
  let : SecondCountableTopology (THW020.HilbertJet g j) := inferInstance
  let S := DEDUP17.formSpace g r j O
  let : IsClosed (S : Set (THW020.HilbertJet g j)) := DEDUP17.formSpace_closed g r j O
  let : CompleteSpace S := IsClosed.completeSpace_coe
  let E := THW020.hilbertJetEquiv g j
  let P : Jet g j →L[ℂ] S := S.orthogonalProjectionOnto.comp E.symm.toContinuousLinearMap
  let I := DEDUP17.formScalar g r j O
  have hPeq : ∀ᵐ x ∂μ, (P (v x) : THW020.HilbertJet g j) = E.symm (v x) := by
    filter_upwards [hform] with x hx
    let y : S := ⟨E.symm (v x), by
      change E (E.symm (v x)) ∈ formDomain g r j O true
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx⟩
    exact congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self y)
  have hPscalar : ∀ᵐ x ∂μ, I (P (v x)) = (v x).1 := by
    filter_upwards [hPeq] with x hx
    change (E (P (v x) : THW020.HilbertJet g j)).1 = _
    rw [hx, ContinuousLinearEquiv.apply_symm_apply]
  have hPnorm : ∀ᵐ x ∂μ, ‖P (v x)‖ ^ 2 = ‖(v x).1‖ ^ 2 + kinetic (v x) := by
    filter_upwards [hPeq] with x hx
    change ‖(P (v x) : THW020.HilbertJet g j)‖ ^ 2 = _
    rw [hx, THW020.hilbertJet_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
  let z := DEDUP17.formVector τ hτ
  have hs : Summable (fun n => (c * τ.weight n) * ‖z n‖ ^ 2) := by
    simpa only [mul_assoc] using (DEDUP17.formVector_energy_summable hτ hk).mul_left c
  have hr := DEDUP17.weightedRank_summable_of_energy
    (fun n => c * τ.weight n) z (fun n => mul_nonneg hc (hτ.1 n)) hs
  have hp (u t : Scalar g j) : inner ℂ (I.adjoint u)
      (THX006.covariance μ (P ∘ v) (I.adjoint t)) =
        inner ℂ (I.adjoint u)
          ((∑' n, THW009.weightedRank (fun n => c * τ.weight n) z n) (I.adjoint t)) := by
    rw [THX006.covariance_pair (P.comp_memLp' hv).aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm (P.comp_memLp' hv).aestronglyMeasurable).mp
        (P.comp_memLp' hv)), THW009.weightedRank_pair _ _ hr]
    calc
      _ = (c : ℂ) * statePair τ u t := by
        rw [← hpair]
        apply integral_congr_ae
        filter_upwards [hPscalar] with x hx
        simp only [Function.comp_apply, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_right, hx]
      _ = _ := by
        rw [statePair, ← tsum_mul_left]
        apply tsum_congr
        intro n
        by_cases hn : 0 < τ.weight n
        · simp only [ContinuousLinearMap.adjoint_inner_left,
            ContinuousLinearMap.adjoint_inner_right, z, I,
            DEDUP17.formVector_scalar hτ n hn, Complex.ofReal_mul]
          ring
        · have hz := le_antisymm (le_of_not_gt hn) (hτ.1 n)
          simp [hz]
  have ht := covariance_trace_eq_of_compression (P.comp_memLp' hv) I
    (DEDUP17.formScalar_injective g r j O) (fun n => c * τ.weight n) z
    (fun n => mul_nonneg hc (hτ.1 n)) hs hp
  change (∫ x, ‖P (v x)‖ ^ 2 ∂μ) = _ at ht
  rw [integral_congr_ae hPnorm,
    integral_add ((memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst)
      (kinetic_integrable_of_memLp hv), hmass] at ht
  have hsum : (∑' n, (c * τ.weight n) * ‖z n‖ ^ 2) = c * (1 + stateKinetic τ) := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, DEDUP17.formVector_energy_sum hτ hk]
  rw [hsum] at ht
  linarith

end SFLean.Full.W.CFD31

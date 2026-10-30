module

public import SFLean.W.ACAL20.EnergyBasis
public import SFLean.W.THX003.CompactEmbedding
public import SFLean.W.THX006.FormSpectralization
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section

open Classical Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace SFLean.Full.W.ACAL20

open SFLean.Full.Thermal.Energy

theorem covariance_kinetic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {i : ℕ}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r i univ true)
    (hmass : (∫ x, ‖(v x).1‖ ^ 2 ∂μ) = 1)
    {ρ : State g i} (hρ : stateValid r univ ρ)
    (hpair : ∀ u w : Scalar g i, statePair ρ u w =
      ∫ x, inner ℂ u (v x).1 * inner ℂ (v x).1 w ∂μ) :
    finiteKinetic ρ ∧ stateKinetic ρ = ∫ x, kinetic (v x) ∂μ := by
  let := THW008.configLaw_sigmaFinite g i
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let E := THW019.formSubmodule g r i univ true
  let J := THW020.hilbertJetEquiv g i
  let S := THW020.hilbertDomain E
  let : IsClosed (S : Set (THW020.HilbertJet g i)) :=
    (formDomain_closed g r i univ true).preimage J.continuous
  let : CompleteSpace S := IsClosed.completeSpace_coe
  let P : Jet g i →L[ℂ] S := S.orthogonalProjectionOnto.comp J.symm.toContinuousLinearMap
  let Q : S →L[ℂ] Scalar g i := THW020.scalarEmbedding E
  have hP {u : Jet g i} (hu : u ∈ formDomain g r i univ true) :
      J (P u : THW020.HilbertJet g i) = u := by
    have hm : J.symm u ∈ S := by
      change J (J.symm u) ∈ E
      rw [J.apply_symm_apply]
      exact hu
    change J (S.starProjection (J.symm u)) = u
    rw [S.starProjection_eq_self_iff.mpr hm, J.apply_symm_apply]
  have hQ {u : Jet g i} (hu : u ∈ formDomain g r i univ true) : Q (P u) = u.1 :=
    congrArg Prod.fst (hP hu)
  have hiQ : Function.Injective Q := by
    intro u w he
    apply Subtype.ext
    apply J.injective
    exact THW021.ScalarInjectivityStatement_holds g hg r i univ true
      (J u) (J w) u.property w.property he
  have hcQ : IsCompactOperator Q := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact
      Q.toLinearMap (r := 1) zero_lt_one).mpr
    refine ⟨_, THX003.CompactEmbeddingStatement_holds g hg r i true, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    apply subset_closure
    refine ⟨J (u : THW020.HilbertJet g i), ⟨u.property, ?_⟩, rfl⟩
    have hn : ‖(u : THW020.HilbertJet g i)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
    rw [← THW020.hilbertJet_norm_sq]
    nlinarith [norm_nonneg (u : THW020.HilbertJet g i)]
  have hvP : MemLp (fun x => P (v x)) 2 μ := P.comp_memLp' hv
  have h₂P : Integrable (fun x => ‖P (v x)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hvP.aestronglyMeasurable).mp hvP
  have hsρ := THW009.weightedRank_summable ρ.weight (fun n => (ρ.vector n).1)
    hρ.1 hρ.2.1.summable (fun n hn => (hρ.2.2.1 n hn).2)
  have hcov (f : Scalar g i) :
      HasSum (fun n => ρ.weight n * ‖inner ℂ f (Q (P (ρ.vector n)))‖ ^ 2)
        (∫ x, ‖inner ℂ f (Q (P (v x)))‖ ^ 2 ∂μ) := by
    have hd := THW009.weightedRank_diagonal_hasSum ρ.weight
      (fun n => (ρ.vector n).1) hsρ f
    have hscalar := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
    have he : (inner ℂ f ((∑' n, THW009.weightedRank ρ.weight
        (fun n => (ρ.vector n).1) n) f)).re =
        ∫ x, ‖inner ℂ f (Q (P (v x)))‖ ^ 2 ∂μ := by
      rw [THW009.weightedRank_pair _ _ hsρ]
      change (statePair ρ f f).re = _
      rw [hpair]
      rw [← THX006.covariance_pair hv.fst.aestronglyMeasurable hscalar,
        THX006.covariance_diagonal hv.fst.aestronglyMeasurable hscalar,
        Complex.ofReal_re]
      apply integral_congr_ae
      filter_upwards [hform] with x hx
      rw [hQ hx]
    rw [he] at hd
    apply hd.congr_fun
    intro n
    by_cases hn : 0 < ρ.weight n
    · rw [hQ (hρ.2.2.1 n hn).1]
    · have hz : ρ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hρ.1 n)
      simp only [hz, zero_mul]
  have hs := graph_norm_hasSum hvP.aestronglyMeasurable h₂P Q hcQ hiQ
    ρ.weight hρ.1 (fun n => P (ρ.vector n)) hcov
  have he (n : ℕ) : ρ.weight n * ‖P (ρ.vector n)‖ ^ 2 - ρ.weight n =
      ρ.weight n * kinetic (ρ.vector n) := by
    by_cases hn : 0 < ρ.weight n
    · have heq := THW020.hilbertJet_norm_sq (P (ρ.vector n) : THW020.HilbertJet g i)
      rw [hP (hρ.2.2.1 n hn).1, (hρ.2.2.1 n hn).2] at heq
      change ‖P (ρ.vector n)‖ ^ 2 = _ at heq
      rw [heq]
      ring
    · have hz : ρ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hρ.1 n)
      simp only [hz, zero_mul, sub_zero]
  have hsum : HasSum (fun n => ρ.weight n * kinetic (ρ.vector n))
      ((∫ x, ‖P (v x)‖ ^ 2 ∂μ) - 1) := by
    simpa only [he] using hs.sub hρ.2.1
  have hscalar := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  have henergy : Integrable (fun x => kinetic (v x)) μ := by
    have hf (p : Direction i) : Integrable (fun x => ‖(v x).2 p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hv.snd.eval p).aestronglyMeasurable).mp (hv.snd.eval p)
    exact integrable_finsetSum _ (fun p _ => hf p)
  have htotal : (∫ x, ‖P (v x)‖ ^ 2 ∂μ) = 1 + ∫ x, kinetic (v x) ∂μ := by
    calc
      _ = ∫ x, ‖(v x).1‖ ^ 2 + kinetic (v x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hform] with x hx
        have heq := THW020.hilbertJet_norm_sq (P (v x) : THW020.HilbertJet g i)
        change ‖P (v x)‖ ^ 2 = ‖(J (P (v x) : THW020.HilbertJet g i)).1‖ ^ 2 +
          kinetic (J (P (v x) : THW020.HilbertJet g i)) at heq
        rwa [hP hx] at heq
      _ = _ := by rw [integral_add hscalar henergy, hmass]
  refine ⟨hsum.summable, ?_⟩
  change (∑' n, ρ.weight n * kinetic (ρ.vector n)) = _
  rw [hsum.tsum_eq, htotal]
  ring

theorem retained_energy_state
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {i k : ℕ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (hkin : finiteKinetic σ) :
    ∃ ρ : State g i, stateValid r univ ρ ∧ finiteKinetic ρ ∧
      (i+k : ℝ) * stateKinetic ρ = (i : ℝ) * stateKinetic σ ∧
      ∀ u w : Scalar g i, statePair ρ u w =
        ∫ z, inner ℂ u (THX006.sliceEnsemble g i k σ z).1 *
          inner ℂ (THX006.sliceEnsemble g i k σ z).1 w
          ∂Measure.count.prod (configLaw g k) := by
  obtain ⟨ρ, hρ, hpair⟩ := THX006.retained_form_state hσ hkin
  obtain ⟨hf, he⟩ := covariance_kinetic hg (THX006.sliceEnsemble_memLp hσ hkin)
    (THX006.sliceEnsemble_mem_formDomain hσ) (THX006.sliceEnsemble_scalar_integral hσ)
    hρ hpair
  refine ⟨ρ, hρ, hf, ?_, hpair⟩
  rw [he]
  exact THX006.sliceEnsemble_kinetic_integral hσ hkin

end SFLean.Full.W.ACAL20

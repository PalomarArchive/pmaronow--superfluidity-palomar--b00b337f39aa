module

public import SFLean.W.THX006.Ensemble
public import SFLean.W.THW020.Hilbert

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.THX006

open SFLean.Full.Thermal.Energy

variable {Ω : Type*} [MeasurableSpace Ω]

theorem jet_memLp {g : Geometry} {i : ℕ} {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : AEStronglyMeasurable v μ)
    (hs : Integrable (fun x => ‖(v x).1‖ ^ 2) μ)
    (hk : Integrable (fun x => kinetic (v x)) μ) : MemLp v 2 μ := by
  apply MemLp.of_fst_snd
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (continuous_fst.comp_aestronglyMeasurable hv)).mpr hs, MemLp.of_eval ?_⟩
  intro p
  apply (memLp_two_iff_integrable_sq_norm
    (((continuous_apply p).comp continuous_snd).comp_aestronglyMeasurable hv)).mpr
  apply hk.mono'
  · exact ((((continuous_apply p).comp continuous_snd).norm.pow 2).comp_aestronglyMeasurable hv)
  · filter_upwards [] with x
    simp only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun q _ => sq_nonneg ‖(v x).2 q‖) (Finset.mem_univ p)

theorem integral_mem_hilbert_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ H)
    (hS : IsClosed (S : Set H)) {μ : Measure Ω} {f : Ω → H}
    (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, f x ∈ S) : (∫ x, f x ∂μ) ∈ S := by
  letI : IsClosed (S : Set H) := hS
  letI : CompleteSpace S := IsClosed.completeSpace_coe
  have he : S.starProjection (∫ x, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [← S.starProjection.integral_comp_comm hi]
    exact integral_congr_ae (hf.mono (fun x hx => S.starProjection_eq_self_iff.mpr hx))
  exact he ▸ S.starProjection_apply_mem _

theorem integral_mem_formDomain {g : Geometry} {i : ℕ} {r : ℝ}
    {μ : Measure Ω} {v : Ω → Jet g i} (hi : Integrable v μ)
    (hv : ∀ᵐ x ∂μ, v x ∈ formDomain g r i univ true) :
    (∫ x, v x ∂μ) ∈ formDomain g r i univ true := by
  let E := SFLean.Full.W.THW019.formSubmodule g r i univ true
  let J := SFLean.Full.W.THW020.hilbertJetEquiv g i
  let S := SFLean.Full.W.THW020.hilbertDomain E
  have hS : IsClosed (S : Set (SFLean.Full.W.THW020.HilbertJet g i)) :=
    (formDomain_closed g r i univ true).preimage J.continuous
  have hmem := integral_mem_hilbert_submodule S hS
    (J.symm.toContinuousLinearMap.integrable_comp hi)
    (hv.mono (fun x hx => by
      change J (J.symm (v x)) ∈ E
      change v x ∈ E at hx
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx))
  change J (∫ x, J.symm (v x) ∂μ) ∈ E at hmem
  have hJ : (∫ x, J.symm (v x) ∂μ) = J.symm (∫ x, v x ∂μ) :=
    J.symm.toContinuousLinearMap.integral_comp_comm hi
  rw [hJ, ContinuousLinearEquiv.apply_symm_apply] at hmem
  exact hmem

def jetCovariance {g : Geometry} {i : ℕ} (μ : Measure Ω) (v : Ω → Jet g i)
    (f : Scalar g i) : Jet g i := ∫ x, inner ℂ (v x).1 f • v x ∂μ

theorem jetCovariance_integrable {g : Geometry} {i : ℕ} {μ : Measure Ω}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ) (f : Scalar g i) :
    Integrable (fun x => inner ℂ (v x).1 f • v x) μ := by
  have hc : MemLp (fun x => inner ℂ (v x).1 f) 2 μ := hv.fst.inner_const f
  have hm : MemLp (fun x => inner ℂ (v x).1 f • v x) 1 μ := hc.smul hv
  exact memLp_one_iff_integrable.mp hm

theorem jetCovariance_scalar {g : Geometry} {i : ℕ} {μ : Measure Ω}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ) (f : Scalar g i) :
    (jetCovariance μ v f).1 = covariance μ (fun x => (v x).1) f := by
  have hs := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  have hc : covariance μ (fun x => (v x).1) f =
      ∫ x, InnerProductSpace.rankOne ℂ (v x).1 (v x).1 f ∂μ :=
    ContinuousLinearMap.integral_apply (rankOne_integrable hv.fst.aestronglyMeasurable hs) f
  rw [hc]
  change (ContinuousLinearMap.fst ℂ (Scalar g i) (Direction i → Scalar g i))
    (∫ x, inner ℂ (v x).1 f • v x ∂μ) = _
  exact ((ContinuousLinearMap.fst ℂ (Scalar g i) (Direction i → Scalar g i)).integral_comp_comm
    (jetCovariance_integrable hv f)).symm

theorem jetCovariance_mem_formDomain {g : Geometry} {i : ℕ} {r : ℝ} {μ : Measure Ω}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r i univ true) (f : Scalar g i) :
    jetCovariance μ v f ∈ formDomain g r i univ true := by
  apply integral_mem_formDomain (jetCovariance_integrable hv f)
  filter_upwards [hform] with x hx
  exact (SFLean.Full.W.THW019.formSubmodule g r i univ true).smul_mem _ hx

theorem covariance_eigenvector_jet {g : Geometry} {i : ℕ} {r : ℝ} {μ : Measure Ω}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r i univ true)
    {e : ℝ} (he : 0 < e) {f : Scalar g i}
    (hf : covariance μ (fun x => (v x).1) f = (e : ℂ) • f) :
    ∃ u ∈ formDomain g r i univ true, u.1 = f := by
  have hne : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨(e : ℂ)⁻¹ • jetCovariance μ v f,
    (SFLean.Full.W.THW019.formSubmodule g r i univ true).smul_mem _
      (jetCovariance_mem_formDomain hv hform f), ?_⟩
  change (e : ℂ)⁻¹ • (jetCovariance μ v f).1 = f
  rw [jetCovariance_scalar hv, hf, inv_smul_smul₀ hne]

theorem sliceEnsemble_memLp {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (hkin : finiteKinetic σ) :
    MemLp (sliceEnsemble g i k σ) 2 (Measure.count.prod (configLaw g k)) :=
  jet_memLp (sliceEnsemble_stronglyMeasurable g i k σ).aestronglyMeasurable
    (sliceEnsemble_scalar_integrable hσ) (sliceEnsemble_kinetic_integrable hσ hkin)

theorem retained_eigenvector_jet {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (hkin : finiteKinetic σ)
    {e : ℝ} (he : 0 < e) {f : Scalar g i}
    (hf : covariance (Measure.count.prod (configLaw g k))
      (fun z => (sliceEnsemble g i k σ z).1) f = (e : ℂ) • f) :
    ∃ u ∈ formDomain g r i univ true, u.1 = f :=
  covariance_eigenvector_jet (sliceEnsemble_memLp hσ hkin)
    (sliceEnsemble_mem_formDomain hσ) he hf

end SFLean.Full.W.THX006

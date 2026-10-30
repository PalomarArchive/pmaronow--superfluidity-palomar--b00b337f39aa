module

public import SFLean.W.AFD26.CovarianceEnergy
public import SFLean.Full.Contrib.AFD.Localization

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.AFD26

open SFLean.Full.Thermal.Energy SFLean.Full.W.THX006

variable {Ω : Type*} [MeasurableSpace Ω] {g : Geometry} {i : ℕ}

theorem integral_mem_formDomain_region {r : ℝ} {O : Set Point}
    {μ : Measure Ω} {v : Ω → Jet g i} (hi : Integrable v μ)
    (hv : ∀ᵐ x ∂μ, v x ∈ formDomain g r i O true) :
    (∫ x, v x ∂μ) ∈ formDomain g r i O true := by
  let E := SFLean.Full.W.THW019.formSubmodule g r i O true
  let J := SFLean.Full.W.THW020.hilbertJetEquiv g i
  let S := SFLean.Full.W.THW020.hilbertDomain E
  have hS : IsClosed (S : Set (SFLean.Full.W.THW020.HilbertJet g i)) :=
    (formDomain_closed g r i O true).preimage J.continuous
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

theorem jetCovariance_mem_region {r : ℝ} {O : Set Point} {μ : Measure Ω}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r i O true) (f : Scalar g i) :
    jetCovariance μ v f ∈ formDomain g r i O true := by
  apply integral_mem_formDomain_region (jetCovariance_integrable hv f)
  exact hform.mono (fun x hx =>
    (SFLean.Full.W.THW019.formSubmodule g r i O true).smul_mem _ hx)

theorem reconstructedState_valid {r : ℝ} {O : Set Point} {μ : Measure Ω}
    {v : Ω → Jet g i} (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r i O true)
    {τ : State g i} (hτ : spectralStateValid τ)
    (he : ∀ n, 0 < τ.weight n →
      covariance μ (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1) :
    stateValid r O (reconstructedState μ v τ) := by
  refine ⟨hτ.1, hτ.2.1, ?_, hτ.2.2.2⟩
  intro n hn
  refine ⟨?_, hτ.2.2.1 n hn⟩
  change reconstructedJet μ v τ n ∈ _
  rw [reconstructedJet_eq hv τ n (he n hn) hn]
  exact (SFLean.Full.W.THW019.formSubmodule g r i O true).smul_mem _
    (jetCovariance_mem_region hv hform (τ.vector n).1)

theorem reconstructedState_kernel (μ : Measure Ω) (v : Ω → Jet g i)
    (τ : State g i) :
    stateKernel (reconstructedState μ v τ) = stateKernel τ := rfl

theorem formDomain_region_mono {r : ℝ} {O P : Set Point} (hOP : O ⊆ P) :
    formDomain g r i O true ⊆ formDomain g r i P true := by
  apply closure_mono
  rintro u ⟨f, hs, hp, hc, hsupport, hb, hf, hd, hu⟩
  refine ⟨f, hs, hp, hc, ?_, hb, hf, hd, hu⟩
  intro X hX
  obtain ⟨hregion, hpair⟩ := hsupport hX
  exact ⟨fun k => ⟨(hregion k).1, hOP (hregion k).2⟩, hpair⟩

theorem stateValid_region_mono {r : ℝ} {O P : Set Point} {τ : State g i}
    (hOP : O ⊆ P) (hτ : stateValid r O τ) : stateValid r P τ :=
  ⟨hτ.1, hτ.2.1, fun n hn =>
    ⟨formDomain_region_mono hOP (hτ.2.2.1 n hn).1, (hτ.2.2.1 n hn).2⟩,
    hτ.2.2.2⟩

theorem finiteEntropy_of_kineticControl
    (hke : SFLean.Full.Contrib.AFD.KineticEntropyStatement)
    (hg : geometryValid g) {r : ℝ} {O : Set Point} {τ : State g i}
    (hτ : stateValid r O τ) (hk : finiteKinetic τ)
    (hfinite : pointLaw g univ ≠ ⊤) : finiteEntropy τ := by
  obtain ⟨C, _, hC⟩ := hke
  exact (hC (by norm_num) g hg r i univ τ isOpen_univ
    (ne_top_of_le_ne_top hfinite (measure_mono (subset_univ _)))
    (stateValid_region_mono (subset_univ O) hτ) hk 1 zero_lt_one).1

end SFLean.Full.W.AFD26

module

public import SFLean.W.THX006.JetReconstruction

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.THX006

open SFLean.Full.Thermal.Energy

theorem operator_form_spectralization {g : Geometry} {i : ℕ} {r : ℝ}
    (A : OAI.HardSphere.Density.Operator (Scalar g i))
    (hjet : ∀ (e : ℝ) (f : Scalar g i), 0 < e →
      A.toCLM f = (e : ℂ) • f → ∃ u ∈ formDomain g r i univ true, u.1 = f) :
    ∃ ρ : State g i, stateValid r univ ρ ∧
      ∀ u v : Scalar g i, statePair ρ u v = inner ℂ u (A.toCLM v) := by
  obtain ⟨I, b, p, hp, hs, he⟩ := SFLean.Full.W.THW010.density_positive_eigenbasis A
  let S := Function.support p
  have hlift (s : S) : ∃ u ∈ formDomain g r i univ true, u.1 = b s.val :=
    hjet (p s.val) (b s.val) (lt_of_le_of_ne (hp s.val) (Ne.symm s.property)) (he s.val)
  choose q hqform hqscalar using hlift
  let : Encodable S := hs.summable.countable_support.toEncodable
  let f : S → ℕ := Encodable.encode
  have hf : Function.Injective f := Encodable.encode_injective
  let w : ℕ → ℝ := Function.extend f (fun s : S => p s.val) 0
  let v : ℕ → Jet g i := Function.extend f q 0
  have hw (s : S) : w (f s) = p s.val := hf.extend_apply _ _ s
  have hv (s : S) : v (f s) = q s := hf.extend_apply _ _ s
  have hwzero (n : ℕ) (hn : n ∉ Set.range f) : w n = 0 :=
    Function.extend_apply' _ _ n hn
  have hwrange (n : ℕ) (hn : 0 < w n) : n ∈ Set.range f := by
    by_contra h
    exact (lt_irrefl (0 : ℝ)) (hwzero n h ▸ hn)
  let ρ : State g i := ⟨w, v⟩
  refine ⟨ρ, ?_, ?_⟩
  · change (∀ n, 0 ≤ w n) ∧ HasSum w 1 ∧
      (∀ n, 0 < w n → v n ∈ formDomain g r i univ true ∧ ‖(v n).1‖ = 1) ∧
      ∀ n m, 0 < w n → 0 < w m → n ≠ m → inner ℂ (v n).1 (v m).1 = 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n ∈ Set.range f
      · obtain ⟨s, rfl⟩ := hn
        rw [hw]
        exact hp s.val
      · rw [hwzero n hn]
    · exact (hasSum_extend_zero hf).2 (hasSum_subtype_support.2 hs)
    · intro n hn
      obtain ⟨s, rfl⟩ := hwrange n hn
      rw [hv, hqscalar]
      exact ⟨hqform s, b.orthonormal.norm_eq_one s.val⟩
    · intro n m hn hm hnm
      obtain ⟨s, rfl⟩ := hwrange n hn
      obtain ⟨t, rfl⟩ := hwrange m hm
      rw [hv, hv, hqscalar, hqscalar]
      apply b.orthonormal.inner_eq_zero
      intro hst
      exact hnm (congrArg f (Subtype.ext hst))
  · intro u z
    change (∑' n, (w n : ℂ) * inner ℂ u (v n).1 * inner ℂ (v n).1 z) =
      inner ℂ u (A.toCLM z)
    apply HasSum.tsum_eq
    apply (hf.hasSum_iff ?_).1
    · have hpair := SFLean.Full.W.THW010.eigenbasis_hasSum_pair b A.toCLM p he u z
      have hsub : HasSum
          (fun s : S => (p s.val : ℂ) * inner ℂ u (b s.val) * inner ℂ (b s.val) z)
          (inner ℂ u (A.toCLM z)) := by
        apply (hasSum_subtype_iff_of_support_subset ?_).2 hpair
        intro a ha
        change p a ≠ 0
        intro hz
        exact ha (by simp [hz])
      simpa only [Function.comp_def, hw, hv, hqscalar] using hsub
    · intro n hn
      simp only [hwzero n hn, Complex.ofReal_zero, zero_mul]

theorem covariance_form_state {Ω : Type*} [MeasurableSpace Ω]
    {g : Geometry} {i : ℕ} {r : ℝ} {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r i univ true)
    (hmass : (∫ x, ‖(v x).1‖ ^ 2 ∂μ) = 1) :
    ∃ ρ : State g i, stateValid r univ ρ ∧
      ∀ u w : Scalar g i, statePair ρ u w =
        ∫ x, inner ℂ u (v x).1 * inner ℂ (v x).1 w ∂μ := by
  letI := SFLean.Full.W.THW008.configLaw_sigmaFinite g i
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hs := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  obtain ⟨A, hA⟩ := covariance_operator hv.fst.aestronglyMeasurable hs hmass
  obtain ⟨ρ, hρ, hpair⟩ := operator_form_spectralization A (fun e f he hf =>
    covariance_eigenvector_jet hv hform he (by rwa [← hA]))
  refine ⟨ρ, hρ, fun u w => ?_⟩
  rw [hpair, hA]
  exact covariance_pair hv.fst.aestronglyMeasurable hs u w

theorem retained_form_state {g : Geometry} {i k : ℕ} {r : ℝ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (hkin : finiteKinetic σ) :
    ∃ ρ : State g i, stateValid r univ ρ ∧
      ∀ u v : Scalar g i, statePair ρ u v =
        ∫ z, inner ℂ u (sliceEnsemble g i k σ z).1 *
          inner ℂ (sliceEnsemble g i k σ z).1 v
          ∂Measure.count.prod (configLaw g k) :=
  covariance_form_state (sliceEnsemble_memLp hσ hkin)
    (sliceEnsemble_mem_formDomain hσ) (sliceEnsemble_scalar_integral hσ)

end SFLean.Full.W.THX006

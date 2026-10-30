module

public import SFLean.Full.Magnetic.SpectralNodes
public import OAI.Analysis.HardSphere.Geometry.FirstVariation
public import OAI.Analysis.HardSphere.Cutoffs.SmoothCutoff

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX119
open SFLean.Full.Magnetic SFLean.Full.Operators

theorem circleLaw_eq (L : SFLean.Full.Operators.Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : SFLean.Full.Operators.Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem torusLaw_finite (p : Problem) : IsFiniteMeasure (torusLaw p.N p.M) := by
  rw [torusLaw_eq]
  infer_instance

theorem permute_preserving (p : Problem) (σ : Equiv.Perm (Fin p.N)) :
    MeasurePreserving (torusPermute (L := p.M) σ) (torusLaw p.N p.M)
      (torusLaw p.N p.M) := by
  letI : IsFiniteMeasure (circleLaw p.M) := by rw [circleLaw_eq]; infer_instance
  have h := measurePreserving_piCongrLeft
    (fun _ : Fin p.N => Measure.pi (fun _ : Fin 3 => circleLaw p.M)) σ.symm
  convert h using 1
  · funext X i
    simp [torusPermute, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

def pullback (p : Problem) (σ : Equiv.Perm (Fin p.N)) : Hilbert p →L[ℂ] Hilbert p :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permute_preserving p σ)).toContinuousLinearMap

theorem pullback_ae (p : Problem) (σ : Equiv.Perm (Fin p.N)) (f : Hilbert p) :
    pullback p σ f =ᵐ[torusLaw p.N p.M] fun X => f (torusPermute σ X) :=
  Lp.coeFn_compMeasurePreserving f (permute_preserving p σ)

def outside (p : Problem) (h : IsOpen p.domain) : Hilbert p →L[ℂ] Hilbert p :=
  OAI.L2Multiplier.clm (p.domainᶜ.indicator (fun _ => (1 : ℂ)))
    ((memLp_top_const (1 : ℂ)).indicator h.measurableSet.compl)

theorem outside_eq_zero_iff (p : Problem) (h : IsOpen p.domain) (f : Hilbert p) :
    outside p h f = 0 ↔ Supported (torusLaw p.N p.M) p.domain f := by
  have hc := OAI.L2Multiplier.coe_clm (p.domainᶜ.indicator (fun _ => (1 : ℂ)))
    ((memLp_top_const (1 : ℂ)).indicator h.measurableSet.compl) f
  change outside p h f =ᵐ[torusLaw p.N p.M] _ at hc
  constructor
  · intro hz
    filter_upwards [hc, Lp.coeFn_zero ℂ 2 (torusLaw p.N p.M)] with X hX h0
    rw [hz, h0] at hX
    intro hnot
    simpa [hnot] using hX.symm
  · intro hz
    apply Lp.ext
    filter_upwards [hc, hz, Lp.coeFn_zero ℂ 2 (torusLaw p.N p.M)] with X hX hzero h0
    rw [hX, h0]
    by_cases hmem : X ∈ p.domain
    · simp [hmem]
    · simp [hmem, hzero hmem]

def supportedSymmetric (p : Problem) (h : IsOpen p.domain) : Submodule ℂ (Hilbert p) :=
  (outside p h).ker ⊓
    ⨅ σ : Equiv.Perm (Fin p.N), (pullback p σ - ContinuousLinearMap.id ℂ (Hilbert p)).ker

theorem mem_supportedSymmetric (p : Problem) (h : IsOpen p.domain) (f : Hilbert p) :
    f ∈ supportedSymmetric p h ↔
      Supported (torusLaw p.N p.M) p.domain f ∧
      ∀ σ : Equiv.Perm (Fin p.N),
        (fun X => f (torusPermute σ X)) =ᵐ[torusLaw p.N p.M] f := by
  simp only [supportedSymmetric, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  change (outside p h f = 0 ∧ ∀ σ : Equiv.Perm (Fin p.N), pullback p σ f - f = 0) ↔ _
  simp only [sub_eq_zero, outside_eq_zero_iff]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hs, fun σ => ?_⟩
    have hc := pullback_ae p σ f
    rw [hf σ] at hc
    exact hc.symm
  · rintro ⟨hs, hf⟩
    exact ⟨hs, fun σ => Lp.ext ((pullback_ae p σ f).trans (hf σ))⟩

theorem supportedSymmetric_closed (p : Problem) (h : IsOpen p.domain) :
    IsClosed (supportedSymmetric p h : Set (Hilbert p)) := by
  simp only [supportedSymmetric, Submodule.coe_inf, Submodule.coe_iInf]
  exact (outside p h).isClosed_ker.inter
    (isClosed_iInter fun σ => (pullback p σ - ContinuousLinearMap.id ℂ (Hilbert p)).isClosed_ker)

theorem scalar_continuous (p : Problem) : Continuous (scalar : Jet p → Hilbert p) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction p.N) => Hilbert p) none).continuous

theorem symSmoothJets_scalar (p : Problem) {u : Jet p} (hu : u ∈ symSmoothJets p)
    (h : IsOpen p.domain) : scalar u ∈ supportedSymmetric p h := by
  rcases hu with ⟨f, ht, hs, hf, hg, rfl⟩
  have he : scalar (testJet p f) = hf.toLp f := by simp [testJet, toL2, hf, scalar, makeJet]
  rw [he, mem_supportedSymmetric]
  constructor
  · filter_upwards [hf.coeFn_toLp] with X hX
    intro hout
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hout (ht.2.2 hmem))
  · intro σ
    filter_upwards [hf.coeFn_toLp,
      (permute_preserving p σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp]
      with X hX hp
    exact hp.trans ((hs σ X).trans hX.symm)

theorem physicalSpace_le_supportedSymmetric (p : Problem) (h : IsOpen p.domain) :
    physicalSpace (symFormDomain p) ≤ supportedSymmetric p h := by
  have hd : symFormDomain p ⊆
      (scalar : Jet p → Hilbert p) ⁻¹' (supportedSymmetric p h : Set (Hilbert p)) :=
    closure_minimal (fun _ hu => symSmoothJets_scalar p hu h)
      ((supportedSymmetric_closed p h).preimage (scalar_continuous p))
  apply Submodule.topologicalClosure_minimal _ _ (supportedSymmetric_closed p h)
  apply Submodule.span_le.mpr
  rintro f ⟨u, hu, rfl⟩
  exact hd hu

theorem smoothScalar_mem_physicalSpace (p : Problem) {f : State p → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y)))
    (hsupp : tsupport f ⊆ p.domain)
    (hsym : ∀ (σ : Equiv.Perm (Fin p.N)) X, f (torusPermute σ X) = f X)
    (hf : MemLp f 2 (torusLaw p.N p.M)) :
    hf.toLp f ∈ physicalSpace (symFormDomain p) := by
  letI := torusLaw_finite p
  have hg : ∀ d, MemLp (torusDerivative p.N p.M f d) 2 (torusLaw p.N p.M) := fun d =>
    (OAI.HardSphere.continuous_coordDerivative hs d).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu : testJet p f ∈ symSmoothJets p :=
    ⟨f, ⟨hs, HasCompactSupport.of_compactSpace _, hsupp⟩, hsym, hf, hg, rfl⟩
  have he : scalar (testJet p f) = hf.toLp f := by simp [testJet, toL2, hf, scalar, makeJet]
  exact he ▸ (Submodule.span ℂ (scalar '' symFormDomain p)).le_topologicalClosure
    (Submodule.subset_span ⟨testJet p f, subset_closure hu, rfl⟩)

end SFLean.Full.W.MGX119

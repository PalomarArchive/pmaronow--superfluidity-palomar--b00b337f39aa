module

public import SFLean.Full.Contrib.CC01.Rot.Inputs
public import SFLean.W.MGX119.SymmetricTests

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Operators
open SFLean.Full.W

def jetPull (p : Problem) (σ : Equiv.Perm (Fin p.N)) : Jet p →L[ℂ] Jet p where
  toFun u := makeJet (MGX119.pullback p σ (scalar u))
    (fun d => MGX119.pullback p σ (gradient u (σ.symm d.1, d.2)))
  map_add' u v := by
    apply PiLp.ext
    intro d
    cases d <;> simp [makeJet, scalar, Operators.gradient, map_add]
  map_smul' c u := by
    apply PiLp.ext
    intro d
    cases d <;> simp [makeJet, scalar, Operators.gradient, map_smul]
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro d
    cases d with
    | none => exact (MGX119.pullback p σ).continuous.comp (MGX107.scalarMap p).continuous
    | some d =>
      exact (MGX119.pullback p σ).continuous.comp
        (MGX107.gradientMap p (σ.symm d.1, d.2)).continuous

theorem scalar_jetPull (p : Problem) (σ : Equiv.Perm (Fin p.N)) (u : Jet p) :
    scalar (jetPull p σ u) = MGX119.pullback p σ (scalar u) := rfl

theorem gradient_jetPull (p : Problem) (σ : Equiv.Perm (Fin p.N)) (u : Jet p) (d : Paths.Direction p.N) :
    gradient (jetPull p σ u) d = MGX119.pullback p σ (gradient u (σ.symm d.1, d.2)) := rfl

theorem derivative_permute (p : Problem) {f : State p → ℂ} (hf : Test p f)
    (σ : Equiv.Perm (Fin p.N)) (d : Paths.Direction p.N) :
    torusDerivative p.N p.M (f ∘ torusPermute σ) d =
      torusDerivative p.N p.M f (σ.symm d.1, d.2) ∘ torusPermute σ := by
  funext X
  change (fderiv ℝ ((fun Y => f (project p.N p.M Y)) ∘ OAI.HardSphere.permuteLift σ)
    (representative p.N p.M X)) (Pi.single d.1 (Pi.single d.2 1)) = _
  rw [fderiv_comp _ (hf.1.differentiable (by simp)).differentiableAt
    (OAI.HardSphere.permuteLift σ).differentiableAt, (OAI.HardSphere.permuteLift σ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    OAI.HardSphere.permuteLift_direction]
  rfl

theorem test_permute (p : Problem) (hpi : PermutationInvariant p) {f : State p → ℂ}
    (hf : Test p f) (σ : Equiv.Perm (Fin p.N)) : Test p (f ∘ torusPermute σ) := by
  refine ⟨hf.1.comp (OAI.HardSphere.permuteLift σ).contDiff,
    HasCompactSupport.of_compactSpace _, ?_⟩
  intro X hX
  exact (hpi.1 σ X).mpr (hf.2.2 (tsupport_comp_subset_preimage
    (f := torusPermute σ) f (continuous_pi fun i => continuous_apply (σ i)) hX))

theorem testJet_permute (p : Problem) (hpi : PermutationInvariant p) {f : State p → ℂ}
    (hf : Test p f) (σ : Equiv.Perm (Fin p.N)) :
    testJet p (f ∘ torusPermute σ) = jetPull p σ (testJet p f) := by
  have hf0 := MGX042.smooth_memLp hf.1
  have hf1 := fun d => MGX042.smooth_memLp (MGX042.torus_partial_smooth hf.1 d)
  have ht := test_permute p hpi hf σ
  have hg0 := MGX042.smooth_memLp ht.1
  have hg1 := fun d => MGX042.smooth_memLp (MGX042.torus_partial_smooth ht.1 d)
  rw [MGX107.testJet_eq p _ hg0 hg1, MGX107.testJet_eq p _ hf0 hf1]
  apply PiLp.ext
  intro d
  cases d with
  | none =>
    change hg0.toLp _ = MGX119.pullback p σ (hf0.toLp _)
    apply Lp.ext
    filter_upwards [hg0.coeFn_toLp, MGX119.pullback_ae p σ (hf0.toLp _),
      (MGX119.permute_preserving p σ).quasiMeasurePreserving.ae_eq_comp hf0.coeFn_toLp]
      with X h0 hP hfX
    exact h0.trans (hP.trans hfX).symm
  | some d =>
    change (hg1 d).toLp _ = MGX119.pullback p σ ((hf1 (σ.symm d.1, d.2)).toLp _)
    apply Lp.ext
    filter_upwards [(hg1 d).coeFn_toLp,
      MGX119.pullback_ae p σ ((hf1 (σ.symm d.1, d.2)).toLp _),
      (MGX119.permute_preserving p σ).quasiMeasurePreserving.ae_eq_comp
        (hf1 (σ.symm d.1, d.2)).coeFn_toLp] with X h0 hP hfX
    dsimp only [Function.comp_def] at hfX
    rw [h0, hP, hfX]
    exact congrFun (derivative_permute p hf σ d) X

theorem jetPull_mem (p : Problem) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) {u : Jet p} (hu : u ∈ formDomain p) :
    jetPull p σ u ∈ formDomain p := by
  apply map_mem_closure (jetPull p σ).continuous hu
  intro v hv
  obtain ⟨f, hf, rfl⟩ := MGX045.smoothJet_eq_testJet hv
  have ht := test_permute p hpi hf σ
  have hm := MGX042.smooth_memLp ht.1
  have hg := fun d => MGX042.smooth_memLp (MGX042.torus_partial_smooth ht.1 d)
  refine ⟨f ∘ torusPermute σ, ht.1, ht.2.1, ht.2.2, hm, hg, ?_⟩
  exact (testJet_permute p hpi hf σ).symm.trans (MGX107.testJet_eq p _ hm hg)

def jetSum (p : Problem) : Jet p →L[ℂ] Jet p := ∑ σ : Equiv.Perm (Fin p.N), jetPull p σ

theorem scalar_jetSum (p : Problem) (u : Jet p) :
    scalar (jetSum p u) = ∑ σ : Equiv.Perm (Fin p.N), MGX119.pullback p σ (scalar u) := by
  change (MGX107.scalarMap p) (jetSum p u) = _
  simp only [jetSum, sum_apply, map_sum, MGX107.scalarMap, scalar_jetPull]
  rfl

theorem jetSum_mem (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    {u : Jet p} (hu : u ∈ formDomain p) : jetSum p u ∈ symFormDomain p := by
  apply map_mem_closure (jetSum p).continuous hu
  intro v hv
  obtain ⟨f, hf, rfl⟩ := MGX045.smoothJet_eq_testJet hv
  let g := MGX119.symmetrize p f
  have hg : Test p g := ⟨MGX119.symmetrize_smooth p hf.1,
    HasCompactSupport.of_compactSpace _, MGX119.symmetrize_support p hpi hf.2.2⟩
  have hm := MGX042.smooth_memLp hg.1
  have hd := fun d => MGX042.smooth_memLp (MGX042.torus_partial_smooth hg.1 d)
  have hz : testJet p g ∈ symSmoothJets p :=
    ⟨g, hg, MGX119.symmetrize_invariant p f, hm, hd, rfl⟩
  have hw : jetSum p (testJet p f) ∈ formDomain p := by
    rw [jetSum, sum_apply]
    change (∑ σ : Equiv.Perm (Fin p.N), jetPull p σ (testJet p f)) ∈ MGX045.domainSubmodule p
    apply Submodule.sum_mem
    intro σ _
    exact jetPull_mem p hpi σ (subset_closure hv)
  have hscalar : scalar (jetSum p (testJet p f)) = scalar (testJet p g) := by
    have hmf := MGX042.smooth_memLp hf.1
    have hs (h : State p → ℂ) (hh : MemLp h 2 (torusLaw p.N p.M)) :
        scalar (testJet p h) = hh.toLp h := by simp [testJet, toL2, hh, scalar, makeJet]
    rw [scalar_jetSum, hs f hmf, hs g hm]
    exact MGX119.symmetrize_toLp p hmf hm
  have he := (MGX081.R09LinearGraphStatement_holds p hp).2 hw
    (MGX118.symFormDomain_subset_formDomain p (subset_closure hz)) hscalar
  exact he.symm ▸ hz

end SFLean.Full.W.CC01.Rot

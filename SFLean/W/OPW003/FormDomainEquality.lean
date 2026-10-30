module

public import SFLean.Full.Defs.Operators.OAIBridge
public import SFLean.W.OPW003.SymmetricTests

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW003

def jetHomeomorph {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L) :
    TorusJet N L ≃ₜ OAI.HardSphere.Jet N L where
  toFun := oaiJetMap e
  invFun := fun u => makeJet (e.symm u.1) (fun p => e.symm (u.2 p))
  left_inv u := by
    apply (WithLp.ext_iff 2).mpr
    funext p
    cases p with
    | none => exact e.symm_apply_apply _
    | some p => exact e.symm_apply_apply _
  right_inv u := by
    apply Prod.ext
    · exact e.apply_symm_apply _
    · funext p
      exact e.apply_symm_apply _
  continuous_toFun :=
    (e.continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Option (Direction N) => TorusL2 N L) none)).prodMk
      (continuous_pi fun p => e.continuous.comp
        (PiLp.continuous_apply 2 (fun _ : Option (Direction N) => TorusL2 N L) (some p)))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => by
    cases p with
    | none => exact e.symm.continuous.comp continuous_fst
    | some p => exact e.symm.continuous.comp ((continuous_apply p).comp continuous_snd))

lemma transport_toLp (hlaw : OAINamedLawStatement) {N : ℕ} {L : Length}
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L)
    (he : OAIIdentityTransport e) {f : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L))
    (hg : MemLp f 2 (MeasureSpace.volume : Measure (Configuration N L))) :
    e (hf.toLp f) = hg.toLp f := by
  apply Lp.ext
  have hh := (he (hf.toLp f)).trans (MemLp.coeFn_toLp hf)
  have hfilter : MeasureTheory.ae
      (MeasureSpace.volume : Measure (Configuration N L)) ≤ MeasureTheory.ae (torusLaw N L) := by
    rw [hlaw N L]
  exact Filter.EventuallyEq.trans (Filter.Eventually.filter_mono hfilter hh)
    (MemLp.coeFn_toLp hg).symm

lemma image_torusSmoothJets (hlaw : OAINamedLawStatement) (N : ℕ) (L : Length) (a : ℝ)
    (e : TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L)
    (he : OAIIdentityTransport e) :
    oaiJetMap e '' torusSmoothJets N L a = symmetricTestJets N L a := by
  ext v
  constructor
  · rintro ⟨u, ⟨f, hs, hc, ha, hsym, hf, hg, rfl⟩, rfl⟩
    let g : OAI.HardSphere.SmoothTest N L a :=
      { toFun := f
        smooth := hs
        compact := hc
        support_allowed := by
          rw [← oaiAllowedEquality N L a]
          exact ha
        memLp := by
          rw [← hlaw N L]
          exact hf
        partial_memLp := by
          intro p
          change MemLp (torusDerivative N L f p) 2 _
          rw [← hlaw N L]
          exact hg p }
    refine ⟨g, hsym, ?_⟩
    apply Prod.ext
    · exact (transport_toLp hlaw e he hf g.memLp).symm
    · funext p
      exact (transport_toLp hlaw e he (hg p) (g.partial_memLp p)).symm
  · rintro ⟨f, hsym, rfl⟩
    have hf : MemLp f.toFun 2 (torusLaw N L) := by
      rw [hlaw N L]
      exact f.memLp
    have hg : ∀ p, MemLp (torusDerivative N L f.toFun p) 2 (torusLaw N L) := by
      intro p
      rw [hlaw N L]
      exact f.partial_memLp p
    refine ⟨makeJet (hf.toLp f.toFun)
      (fun p => (hg p).toLp (torusDerivative N L f.toFun p)), ?_, ?_⟩
    · refine ⟨f.toFun, f.smooth, f.compact, ?_, hsym, hf, hg, rfl⟩
      rw [oaiAllowedEquality N L a]
      exact f.support_allowed
    · apply Prod.ext
      · exact transport_toLp hlaw e he hf f.memLp
      · funext p
        exact transport_toLp hlaw e he (hg p) (f.partial_memLp p)

theorem OAIFormDomainEqualityStatement_holds : OAIFormDomainEqualityStatement := by
  intro hlaw N L a e he
  change jetHomeomorph e '' closure (torusSmoothJets N L a) = _
  rw [(jetHomeomorph e).image_closure]
  change closure (oaiJetMap e '' torusSmoothJets N L a) = _
  rw [image_torusSmoothJets hlaw N L a e he, closure_symmetricTestJets]

end SFLean.Full.W.OPW003

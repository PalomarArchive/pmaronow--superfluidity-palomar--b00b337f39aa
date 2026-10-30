module

public import SFLean.Full.Operators.Foundation
public import OAI.Analysis.HardSphere.Fourier.FreeCompactForm

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW019

open SFLean.Full.Operators

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw
  have hr : realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl
  rw [hr, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

def lpLawEquiv {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

theorem lpLawEquiv_toLp {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : μ = ν) (f : X → ℂ) (hf : MemLp f 2 μ) :
    lpLawEquiv μ ν h (hf.toLp f) = (h ▸ hf).toLp f := by
  subst ν
  rfl

def scalarEquiv (N : ℕ) (L : Length) :
    TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L :=
  lpLawEquiv _ _ (torusLaw_eq N L)

def jetEquiv (N : ℕ) (L : Length) :
    TorusJet N L ≃ₗᵢ[ℂ] OAI.HardSphere.HilbertJet N L :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => scalarEquiv N L)

theorem torusDerivative_zero (N : ℕ) (L : Length) (p : Direction N) :
    torusDerivative N L 0 p = 0 := by
  funext X
  simp [torusDerivative]

theorem torusDerivative_add {N : ℕ} {L : Length} {f g : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => g (project N L Y)))
    (p : Direction N) :
    torusDerivative N L (f + g) p = torusDerivative N L f p + torusDerivative N L g p := by
  funext X
  simp only [torusDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

theorem torusDerivative_smul {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)))
    (c : ℂ) (p : Direction N) :
    torusDerivative N L (c • f) p = c • torusDerivative N L f p := by
  funext X
  simp only [torusDerivative, Pi.smul_apply]
  rw [fderiv_fun_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

def smoothJetsSubmodule (N : ℕ) (L : Length) (a : ℝ) : Submodule ℂ (TorusJet N L) where
  carrier := torusSmoothJets N L a
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp, MemLp.zero,
      fun p => ?_, ?_⟩
    · rw [torusDerivative_zero]
      exact MemLp.zero
    · apply (WithLp.ext_iff 2).mpr
      funext p
      cases p <;> simp [makeJet, torusDerivative_zero]
  add_mem' := by
    rintro u v ⟨f, hf, hcf, haf, hsf, hLf, hGf, rfl⟩
      ⟨g, hg, hcg, hag, hsg, hLg, hGg, rfl⟩
    refine ⟨f + g, hf.add hg, hcf.add hcg,
      (tsupport_add _ _).trans (union_subset haf hag), ?_, hLf.add hLg, fun p => ?_, ?_⟩
    · intro σ X
      simp only [Pi.add_apply, hsf, hsg]
    · rw [torusDerivative_add hf hg]
      exact (hGf p).add (hGg p)
    · apply (WithLp.ext_iff 2).mpr
      funext p
      cases p <;> simp [makeJet, torusDerivative_add hf hg] <;> rfl
  smul_mem' := by
    rintro c u ⟨f, hf, hcf, haf, hsf, hLf, hGf, rfl⟩
    refine ⟨c • f, hf.const_smul c, hcf.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans haf, ?_,
      hLf.const_smul c, fun p => ?_, ?_⟩
    · intro σ X
      simp only [Pi.smul_apply, hsf]
    · rw [torusDerivative_smul hf]
      exact (hGf p).const_smul c
    · apply (WithLp.ext_iff 2).mpr
      funext p
      cases p <;> simp [makeJet, torusDerivative_smul hf] <;> rfl

def formSubmodule (N : ℕ) (L : Length) (a : ℝ) : Submodule ℂ (TorusJet N L) :=
  (smoothJetsSubmodule N L a).topologicalClosure

theorem formSubmodule_carrier (N : ℕ) (L : Length) (a : ℝ) :
    (formSubmodule N L a : Set (TorusJet N L)) = torusFormDomain N L a := rfl

theorem smoothJets_map_mem {N : ℕ} {L : Length} {a : ℝ} {u : TorusJet N L}
    (hu : u ∈ torusSmoothJets N L a) :
    jetEquiv N L u ∈ OAI.HardSphere.hilbertDomain N L a := by
  rcases hu with ⟨f, hf, hcf, haf, _, hLf, hGf, rfl⟩
  let t : OAI.HardSphere.SmoothTest N L a := {
    toFun := f
    smooth := hf
    compact := hcf
    support_allowed := fun X hX i j hij => haf hX i j (ne_of_lt hij)
    memLp := (torusLaw_eq N L) ▸ hLf
    partial_memLp := fun p => (torusLaw_eq N L) ▸ hGf p }
  have ht : OAI.HardSphere.hilbertJetEquiv N L
      (jetEquiv N L (makeJet (hLf.toLp f)
        (fun p => (hGf p).toLp (torusDerivative N L f p)))) = t.jet := by
    apply Prod.ext
    · exact lpLawEquiv_toLp (torusLaw_eq N L) f hLf
    · funext p
      exact lpLawEquiv_toLp (torusLaw_eq N L) (torusDerivative N L f p) (hGf p)
  change OAI.HardSphere.hilbertJetEquiv N L _ ∈
    closure (Set.range (OAI.HardSphere.SmoothTest.jet (N := N) (L := L) (a := a)))
  rw [ht]
  exact subset_closure (mem_range_self t)

theorem formDomain_map_mem {N : ℕ} {L : Length} {a : ℝ} {u : TorusJet N L}
    (hu : u ∈ torusFormDomain N L a) :
    jetEquiv N L u ∈ OAI.HardSphere.hilbertDomain N L a := by
  have h : closure (torusSmoothJets N L a) ⊆
      (jetEquiv N L) ⁻¹' (OAI.HardSphere.hilbertDomain N L a : Set _) :=
    closure_minimal (fun _ hv => smoothJets_map_mem hv)
      ((OAI.HardSphere.hilbertDomain_closed N L a).preimage (jetEquiv N L).continuous)
  exact h hu

theorem TorusCompactEmbeddingStatement_holds :
    SFLean.Full.Operators.TorusCompactEmbeddingStatement := by
  intro N L a ha
  refine ⟨formSubmodule N L a, formSubmodule_carrier N L a, ?_⟩
  let T : formSubmodule N L a →L[ℂ] OAI.HardSphere.hilbertDomain N L a :=
    (((jetEquiv N L).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (formSubmodule N L a).subtypeL).codRestrict (OAI.HardSphere.hilbertDomain N L a)
        (fun u => formDomain_map_mem u.property)
  have heq : (scalarEquiv N L).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((OAI.HardSphere.scalarEmbedding N L a).comp T) =
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L) none).comp
        (formSubmodule N L a).subtypeL := by
    exact ContinuousLinearMap.ext
      (fun u => (scalarEquiv N L).symm_apply_apply (scalar (u : TorusJet N L)))
  rw [← heq]
  exact ((OAI.HardSphere.scalarEmbedding_compact N L ha).comp_clm T).clm_comp
    (scalarEquiv N L).symm.toContinuousLinearEquiv.toContinuousLinearMap

end SFLean.Full.W.OPW019

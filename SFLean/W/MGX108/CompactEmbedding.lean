module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.W.OPW019.TorusCompact

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX108

open SFLean.Full.Magnetic SFLean.Full.Operators

theorem testJet_eq {p : Problem} {f : State p → ℂ}
    (hf : MemLp f 2 (torusLaw p.N p.M))
    (hg : ∀ d, MemLp (torusDerivative p.N p.M f d) 2 (torusLaw p.N p.M)) :
    testJet p f = makeJet (hf.toLp f)
      (fun d => (hg d).toLp (torusDerivative p.N p.M f d)) := by
  simp only [testJet, toL2, dite_eq_left hf, dite_eq_left (hg _)]

/-- The symmetric tests supported in the given labeled domain form a submodule. -/
def symSmoothSubmodule (p : Problem) : Submodule ℂ (Jet p) where
  carrier := symSmoothJets p
  zero_mem' := by
    have hg : ∀ d, MemLp (torusDerivative p.N p.M 0 d) 2 (torusLaw p.N p.M) := by
      intro d
      rw [OPW019.torusDerivative_zero]
      exact MemLp.zero
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      by simp, MemLp.zero, hg, ?_⟩
    rw [testJet_eq MemLp.zero hg]
    apply PiLp.ext
    intro d
    cases d <;> simp [makeJet, OPW019.torusDerivative_zero]
  add_mem' := by
    rintro u v ⟨f, hf, hsf, hLf, hGf, rfl⟩ ⟨g, hg, hsg, hLg, hGg, rfl⟩
    have hgrad : ∀ d, MemLp (torusDerivative p.N p.M (f + g) d) 2
        (torusLaw p.N p.M) := by
      intro d
      rw [OPW019.torusDerivative_add hf.1 hg.1]
      exact (hGf d).add (hGg d)
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩,
      ?_, hLf.add hLg, hgrad, ?_⟩
    · intro σ X
      simp only [Pi.add_apply, hsf, hsg]
    · rw [testJet_eq hLf hGf, testJet_eq hLg hGg, testJet_eq (hLf.add hLg) hgrad]
      apply PiLp.ext
      intro d
      cases d with
      | none => rfl
      | some d =>
        change (hGf d).toLp _ + (hGg d).toLp _ = (hgrad d).toLp _
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall
          (congrFun (OPW019.torusDerivative_add hf.1 hg.1 d).symm)
  smul_mem' := by
    rintro c u ⟨f, hf, hsf, hLf, hGf, rfl⟩
    have hgrad : ∀ d, MemLp (torusDerivative p.N p.M (c • f) d) 2
        (torusLaw p.N p.M) := by
      intro d
      rw [OPW019.torusDerivative_smul hf.1]
      exact (hGf d).const_smul c
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩,
      ?_, hLf.const_smul c, hgrad, ?_⟩
    · intro σ X
      simp only [Pi.smul_apply, hsf]
    · rw [testJet_eq hLf hGf, testJet_eq (hLf.const_smul c) hgrad]
      apply PiLp.ext
      intro d
      cases d with
      | none => rfl
      | some d =>
        change c • (hGf d).toLp _ = (hgrad d).toLp _
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall
          (congrFun (OPW019.torusDerivative_smul hf.1 c d).symm)

def symFormSubmodule (p : Problem) : Submodule ℂ (Jet p) :=
  (symSmoothSubmodule p).topologicalClosure

theorem symFormSubmodule_carrier (p : Problem) :
    (symFormSubmodule p : Set (Jet p)) = symFormDomain p := rfl

theorem symSmoothJets_subset_free (p : Problem) :
    symSmoothJets p ⊆ torusSmoothJets p.N p.M (-1) := by
  rintro u ⟨f, hf, hsf, hLf, hGf, rfl⟩
  refine ⟨f, hf.1, hf.2.1, ?_, hsf, hLf, hGf, testJet_eq hLf hGf⟩
  intro X _ i j _
  exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg _)

theorem symFormDomain_subset_free (p : Problem) :
    symFormDomain p ⊆ torusFormDomain p.N p.M (-1) :=
  closure_mono (symSmoothJets_subset_free p)

/-- Compactness follows by restriction from the free torus form embedding. -/
theorem symFormDomain_compact (p : Problem) :
    HasCompactFormEmbedding (symFormDomain p) := by
  refine ⟨symFormSubmodule p, symFormSubmodule_carrier p, ?_⟩
  let T : symFormSubmodule p →L[ℂ] OAI.HardSphere.hilbertDomain p.N p.M (-1) :=
    (((OPW019.jetEquiv p.N p.M).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (symFormSubmodule p).subtypeL).codRestrict
        (OAI.HardSphere.hilbertDomain p.N p.M (-1))
        (fun u => OPW019.formDomain_map_mem (symFormDomain_subset_free p u.property))
  have heq : (OPW019.scalarEquiv p.N p.M).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((OAI.HardSphere.scalarEmbedding p.N p.M (-1)).comp T) =
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction p.N) => TorusL2 p.N p.M)
        none).comp (symFormSubmodule p).subtypeL := by
    exact ContinuousLinearMap.ext
      (fun u => (OPW019.scalarEquiv p.N p.M).symm_apply_apply (scalar (u : Jet p)))
  rw [← heq]
  exact ((OAI.HardSphere.free_scalarEmbedding_compact p.N p.M).comp_clm T).clm_comp
    (OPW019.scalarEquiv p.N p.M).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem N19CompactEmbeddingStatement_holds :
    SFLean.Full.Magnetic.N19CompactEmbeddingStatement := by
  intro p _ _
  exact symFormDomain_compact p

end SFLean.Full.W.MGX108

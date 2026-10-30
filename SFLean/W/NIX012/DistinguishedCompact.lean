module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.W.OPW019.TorusCompact

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX012

open SFLean.Full.Operators SFLean.Full.Normal

/-- The smooth distinguished tests form a complex linear subspace. -/
def distinguishedSmoothSubmodule (n : ℕ) (L : Length) (a : ℝ) :
    Submodule ℂ (TorusJet (n + 1) L) where
  carrier := distinguishedSmoothJets n L a
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp, MemLp.zero,
      fun p => ?_, ?_⟩
    · rw [OPW019.torusDerivative_zero]
      exact MemLp.zero
    · apply (WithLp.ext_iff 2).mpr
      funext p
      cases p <;> simp [makeJet, OPW019.torusDerivative_zero]
  add_mem' := by
    rintro u v ⟨f, hf, hcf, haf, hsf, hLf, hGf, rfl⟩
      ⟨g, hg, hcg, hag, hsg, hLg, hGg, rfl⟩
    refine ⟨f + g, hf.add hg, hcf.add hcg,
      (tsupport_add _ _).trans (union_subset haf hag), ?_, hLf.add hLg, fun p => ?_, ?_⟩
    · intro σ X
      simp only [Pi.add_apply, hsf, hsg]
    · rw [OPW019.torusDerivative_add hf hg]
      exact (hGf p).add (hGg p)
    · apply (WithLp.ext_iff 2).mpr
      funext p
      cases p <;> simp [makeJet, OPW019.torusDerivative_add hf hg] <;> rfl
  smul_mem' := by
    rintro c u ⟨f, hf, hcf, haf, hsf, hLf, hGf, rfl⟩
    refine ⟨c • f, hf.const_smul c, hcf.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans haf, ?_,
      hLf.const_smul c, fun p => ?_, ?_⟩
    · intro σ X
      simp only [Pi.smul_apply, hsf]
    · rw [OPW019.torusDerivative_smul hf]
      exact (hGf p).const_smul c
    · apply (WithLp.ext_iff 2).mpr
      funext p
      cases p <;> simp [makeJet, OPW019.torusDerivative_smul hf] <;> rfl

def distinguishedFormSubmodule (n : ℕ) (L : Length) (a : ℝ) :
    Submodule ℂ (TorusJet (n + 1) L) :=
  (distinguishedSmoothSubmodule n L a).topologicalClosure

theorem distinguishedFormSubmodule_carrier (n : ℕ) (L : Length) (a : ℝ) :
    (distinguishedFormSubmodule n L a : Set (TorusJet (n + 1) L)) =
      distinguishedDomain n L a := rfl

/-- Forgetting support and permutation constraints gives a free donor test. -/
theorem distinguishedSmooth_map_mem_free
    {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet (n + 1) L}
    (hu : u ∈ distinguishedSmoothJets n L a) :
    OPW019.jetEquiv (n + 1) L u ∈ OAI.HardSphere.hilbertDomain (n + 1) L (-1) := by
  rcases hu with ⟨f, hf, hcf, _, _, hLf, hGf, rfl⟩
  let t : OAI.HardSphere.SmoothTest (n + 1) L (-1) := {
    toFun := f
    smooth := hf
    compact := hcf
    support_allowed := by
      rw [OAI.HardSphere.allowed_of_neg (n + 1) L (by norm_num : (-1 : ℝ) < 0)]
      exact subset_univ _
    memLp := (OPW019.torusLaw_eq (n + 1) L) ▸ hLf
    partial_memLp := fun p => (OPW019.torusLaw_eq (n + 1) L) ▸ hGf p }
  have ht : OAI.HardSphere.hilbertJetEquiv (n + 1) L
      (OPW019.jetEquiv (n + 1) L (makeJet (hLf.toLp f)
        (fun p => (hGf p).toLp (torusDerivative (n + 1) L f p)))) = t.jet := by
    apply Prod.ext
    · exact OPW019.lpLawEquiv_toLp (OPW019.torusLaw_eq (n + 1) L) f hLf
    · funext p
      exact OPW019.lpLawEquiv_toLp (OPW019.torusLaw_eq (n + 1) L)
        (torusDerivative (n + 1) L f p) (hGf p)
  change OAI.HardSphere.hilbertJetEquiv (n + 1) L _ ∈
    closure (Set.range (OAI.HardSphere.SmoothTest.jet (N := n + 1) (L := L) (a := -1)))
  rw [ht]
  exact subset_closure (mem_range_self t)

theorem distinguishedDomain_map_mem_free
    {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet (n + 1) L}
    (hu : u ∈ distinguishedDomain n L a) :
    OPW019.jetEquiv (n + 1) L u ∈ OAI.HardSphere.hilbertDomain (n + 1) L (-1) := by
  have h : closure (distinguishedSmoothJets n L a) ⊆
      OPW019.jetEquiv (n + 1) L ⁻¹'
        (OAI.HardSphere.hilbertDomain (n + 1) L (-1) : Set _) :=
    closure_minimal (fun _ hv => distinguishedSmooth_map_mem_free hv)
      ((OAI.HardSphere.hilbertDomain_closed (n + 1) L (-1)).preimage
        (OPW019.jetEquiv (n + 1) L).continuous)
  exact h hu

theorem DistinguishedCompactStatement_holds :
    SFLean.Full.Normal.DistinguishedCompactStatement := by
  intro n L a
  refine ⟨distinguishedFormSubmodule n L a, distinguishedFormSubmodule_carrier n L a, ?_⟩
  let T : distinguishedFormSubmodule n L a →L[ℂ] OAI.HardSphere.hilbertDomain (n + 1) L (-1) :=
    (((OPW019.jetEquiv (n + 1) L).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (distinguishedFormSubmodule n L a).subtypeL).codRestrict
        (OAI.HardSphere.hilbertDomain (n + 1) L (-1))
        (fun u => distinguishedDomain_map_mem_free u.property)
  have heq : (OPW019.scalarEquiv (n + 1) L).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((OAI.HardSphere.scalarEmbedding (n + 1) L (-1)).comp T) =
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction (n + 1)) => TorusL2 (n + 1) L)
        none).comp (distinguishedFormSubmodule n L a).subtypeL := by
    exact ContinuousLinearMap.ext
      (fun u => (OPW019.scalarEquiv (n + 1) L).symm_apply_apply
        (scalar (u : TorusJet (n + 1) L)))
  rw [← heq]
  exact ((OAI.HardSphere.free_scalarEmbedding_compact (n + 1) L).comp_clm T).clm_comp
    (OPW019.scalarEquiv (n + 1) L).symm.toContinuousLinearEquiv.toContinuousLinearMap

end SFLean.Full.W.NIX012

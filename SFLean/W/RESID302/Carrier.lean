module

public import SFLean.Full.Contrib.CFD23.Model
public import SFLean.W.THW018.Symmetry
public import SFLean.W.THW079.FillingMap

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID302
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CFD23

theorem reindex_labelled_core (g : Geometry) (r : ℝ) (j : ℕ)
    (π : Equiv.Perm (Fin j)) {v : Scalar g j}
    (hv : v ∈ THW018.scalarCoreSubmodule g r j false) :
    THW018.reindexScalar g j π v ∈ THW018.scalarCoreSubmodule g r j false := by
  rcases hv with ⟨u, ⟨f, hf, hp, hc, hs, _, hLp, hd, rfl⟩, rfl⟩
  let F := f ∘ OAI.HardSphere.permuteLift π
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F :=
    hf.comp (OAI.HardSphere.permuteLift π).contDiff
  have hL : MemLp F 2 (configLaw g j) :=
    hLp.comp_measurePreserving (THW018.reindex_measurePreserving g j π)
  have hD (p : Direction j) : MemLp (derivative j F p) 2 (configLaw g j) := by
    rw [THW018.derivative_reindex j (hf.differentiable (by simp)) π p]
    exact (hd (π.symm p.1, p.2)).comp_measurePreserving
      (THW018.reindex_measurePreserving g j π)
  refine ⟨(hL.toLp F, fun p => (hD p).toLp _), ?_, ?_⟩
  · refine ⟨F, hF, ?_, ?_, ?_, by simp, hL, hD, rfl⟩
    · cases g with
      | container _ => trivial
      | torus L => exact fun z X => hp (fun i c => z (π i) c) (fun i => X (π i))
    · cases g with
      | torus _ => trivial
      | container _ =>
        exact hc.comp_isClosedEmbedding
          (OAI.HardSphere.permuteLift π).toHomeomorph.isClosedEmbedding
    · intro X hX
      apply (THW018.allowed_reindex g r j π X).mp
      exact hs (tsupport_comp_subset_preimage f (OAI.HardSphere.permuteLift π).continuous hX)
  · rfl

def oldAverage (g : Geometry) (n : ℕ) : Scalar g (n+1) →L[ℂ] Scalar g (n+1) :=
  (Nat.factorial n : ℂ)⁻¹ •
    ∑ π : Equiv.Perm (Fin n), THW079.permutationCLM g (ARM.fixZero n π)

theorem oldAverage_apply (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    oldAverage g n f = (Nat.factorial n : ℂ)⁻¹ •
      ∑ π : Equiv.Perm (Fin n), THW079.permutationCLM g (ARM.fixZero n π) f := by
  simp [oldAverage]

theorem oldAverage_invariant (g : Geometry) (n : ℕ) (f : Scalar g (n+1))
    (τ : Equiv.Perm (Fin n)) :
    THW079.permutationCLM g (ARM.fixZero n τ) (oldAverage g n f) = oldAverage g n f := by
  have hmul (π σ : Equiv.Perm (Fin n)) :
      ARM.fixZero n (π * σ) = ARM.fixZero n π * ARM.fixZero n σ :=
    (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n)).map_mul π σ
  rw [oldAverage_apply, map_smul, map_sum]
  simp only [THW079.permutationCLM_comp, ← hmul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π => THW079.permutationCLM g (ARM.fixZero n π) f)

theorem oldAverage_core (g : Geometry) (r : ℝ) (n : ℕ)
    {f : Scalar g (n+1)} (hf : f ∈ THW018.scalarCoreSubmodule g r (n+1) false) :
    oldAverage g n f ∈ projectedCarrier g r n false := by
  have hlabel : oldAverage g n f ∈ THW018.scalarCoreSubmodule g r (n+1) false := by
    rw [oldAverage_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro π _
    exact reindex_labelled_core g r (n+1) (ARM.fixZero n π) hf
  obtain ⟨u, hu, he⟩ := hlabel
  change oldAverage g n f ∈ closure _
  apply subset_closure
  refine ⟨u, ⟨subset_closure hu, ?_⟩, he⟩
  intro π
  apply (ARM11.oldLabel_invariant_iff _ π).mpr
  rw [show u.1 = oldAverage g n f from he]
  exact oldAverage_invariant g n f π

theorem oldAverage_carrier (g : Geometry) (r : ℝ) (n : ℕ)
    {f : Scalar g (n+1)} (hf : f ∈ scalarCarrier g r (n+1) false) :
    oldAverage g n f ∈ projectedCarrier g r n false := by
  rw [THW018.scalarCarrier_eq_smooth_closure] at hf
  have hc : IsClosed (projectedCarrier g r n false : Set (Scalar g (n+1))) := isClosed_closure
  exact closure_minimal (fun f hf => oldAverage_core g r n hf)
    (hc.preimage (oldAverage g n).continuous) hf

theorem fullAverage_carrier (g : Geometry) (r : ℝ) (n : ℕ)
    {f : Scalar g (n+1)} (hf : f ∈ scalarCarrier g r (n+1) false) :
    THW018.symmetrizeScalar g (n+1) f ∈ projectedCarrier g r n true := by
  rw [THW018.scalarCarrier_eq_smooth_closure] at hf
  have hm := map_mem_closure (THW018.symmetrizeScalar g (n+1)).continuous hf
    (fun f hf => THW018.symmetrizeScalar_core g r (n+1) hf)
  change _ ∈ scalarCarrier g r (n+1) true
  rw [THW018.scalarCarrier_eq_smooth_closure]
  exact hm

end SFLean.Full.W.RESID302

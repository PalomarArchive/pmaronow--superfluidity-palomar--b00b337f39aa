module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.ARM.Permutation
public import SFLean.W.THW079.Configuration
public import SFLean.W.THX001.FormBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.ARM11

open SFLean.Full.Thermal.Energy

lemma oldLabel_pullback_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Config (n+1)) :
    SFLean.Full.W.THW079.permuteConfig (SFLean.Full.W.ARM.fixZero n π) Y =
      Fin.cons (Y 0) (fun i => Fin.tail Y (π i)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [SFLean.Full.W.THW079.permuteConfig, SFLean.Full.W.ARM.fixZero_zero]
  · simp [SFLean.Full.W.THW079.permuteConfig, SFLean.Full.W.ARM.fixZero_succ, Fin.tail]

lemma oldLabel_invariant_iff {g : Geometry} {n : ℕ} (f : Scalar g (n+1))
    (π : Equiv.Perm (Fin n)) :
    (fun Y => f (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =ᵐ[configLaw g (n+1)] f ↔
      SFLean.Full.W.THW079.permutationCLM g (SFLean.Full.W.ARM.fixZero n π) f = f := by
  have h := SFLean.Full.W.THW079.coe_permutationCLM g
    (SFLean.Full.W.ARM.fixZero n π) f
  simp only [oldLabel_pullback_eq] at h
  constructor
  · intro hf
    exact Lp.ext (h.trans hf)
  · intro hf
    rw [hf] at h
    exact h.symm

def distinguishedSubmodule (g : Geometry) (r : ℝ) (n : ℕ) :
    Submodule ℂ (Jet g (n+1)) where
  carrier := distinguishedDomain g r n
  zero_mem' := by
    refine ⟨(SFLean.Full.W.THW005.domainSubmodule g r (n+1) univ false).zero_mem, ?_⟩
    intro π
    apply (oldLabel_invariant_iff _ π).mpr
    exact map_zero _
  add_mem' := by
    intro u v hu hv
    refine ⟨(SFLean.Full.W.THW005.domainSubmodule g r (n+1) univ false).add_mem
      hu.1 hv.1, ?_⟩
    intro π
    apply (oldLabel_invariant_iff _ π).mpr
    change SFLean.Full.W.THW079.permutationCLM g (SFLean.Full.W.ARM.fixZero n π)
      (u.1 + v.1) = u.1 + v.1
    rw [map_add, (oldLabel_invariant_iff _ π).mp (hu.2 π),
      (oldLabel_invariant_iff _ π).mp (hv.2 π)]
  smul_mem' := by
    intro c u hu
    refine ⟨(SFLean.Full.W.THW005.domainSubmodule g r (n+1) univ false).smul_mem
      c hu.1, ?_⟩
    intro π
    apply (oldLabel_invariant_iff _ π).mpr
    change SFLean.Full.W.THW079.permutationCLM g (SFLean.Full.W.ARM.fixZero n π)
      (c • u.1) = c • u.1
    rw [map_smul, (oldLabel_invariant_iff _ π).mp (hu.2 π)]

lemma distinguished_scalar_injective (g : Geometry) (r : ℝ) (n : ℕ) :
    Set.InjOn Prod.fst (distinguishedDomain g r n) := by
  intro u hu v hv he
  exact SFLean.Full.W.THX001.form_scalar_injOn g r (n+1) univ false hu.1 hv.1 he

end SFLean.Full.W.ARM11

module

public import SFLean.W.CRM14.Carrier
public import SFLean.W.ACAL28.Averaging
public import SFLean.W.ARM11.Domain
public import SFLean.W.THW007.Core

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID315
open SFLean.Full.Thermal.Energy
open SFLean.Full.W CRM14 THW079 THW018 ACAL28

def oldAverageJet (g : Geometry) (n : ℕ) (u : Jet g (n+1)) : Jet g (n+1) :=
  (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n),
    permutationJet g (ARM.fixZero n π) u

theorem oldAverageJet_fst (g : Geometry) (n : ℕ) (u : Jet g (n+1)) :
    (oldAverageJet g n u).1 = oldAverage g n u.1 := by
  rw [oldAverage_apply]
  simp only [oldAverageJet, Prod.smul_fst, Prod.fst_sum]
  rfl

theorem oldAverageJet_mem (g : Geometry) (r : ℝ) (n : ℕ)
    {u : Jet g (n+1)} (hu : u ∈ formDomain g r (n+1) univ false) :
    oldAverageJet g n u ∈ distinguishedDomain g r n := by
  refine ⟨(THW019.formSubmodule g r (n+1) univ false).smul_mem _
    (Submodule.sum_mem _ (fun π _ => permutationJet_domain g r (n+1) _ hu)), ?_⟩
  intro π
  rw [oldAverageJet_fst]
  simpa only [oldPermute_cons] using oldAverage_invariant g n u.1 π

theorem distinguished_permutationJet_fixed (g : Geometry) (r : ℝ) (n : ℕ)
    {u : Jet g (n+1)} (hu : u ∈ distinguishedDomain g r n)
    (π : Equiv.Perm (Fin n)) : permutationJet g (ARM.fixZero n π) u = u := by
  apply form_jet_ext (permutationJet_domain g r (n+1) _ hu.1) hu.1
  exact (ARM11.oldLabel_invariant_iff u.1 π).mp (hu.2 π)

theorem oldAverageJet_pair (g : Geometry) (r : ℝ) (n : ℕ)
    (v u : Jet g (n+1)) (hu : u ∈ distinguishedDomain g r n) :
    kineticInner (oldAverageJet g n v) u = kineticInner v u := by
  have hp (π : Equiv.Perm (Fin n)) :
      kineticInner (permutationJet g (ARM.fixZero n π) v) u = kineticInner v u := by
    calc
      _ = kineticInner (permutationJet g (ARM.fixZero n π) v)
          (permutationJet g (ARM.fixZero n π) u) :=
        congrArg (kineticInner _) (distinguished_permutationJet_fixed g r n hu π).symm
      _ = _ := kineticInner_permutation g _ v u
  have he : kineticInner (oldAverageJet g n v) u =
      (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        kineticInner (permutationJet g (ARM.fixZero n π) v) u := by
    simp only [kineticInner, oldAverageJet, Prod.smul_snd, Prod.snd_sum,
      Pi.smul_apply, Finset.sum_apply, inner_smul_left, sum_inner,
      map_inv₀, map_natCast]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

theorem oldAverage_inner (g : Geometry) (n : ℕ) (v u : Scalar g (n+1))
    (hu : ∀ π : Equiv.Perm (Fin n),
      permutationCLM g (ARM.fixZero n π) u = u) :
    inner ℂ (oldAverage g n v) u = inner ℂ v u := by
  have hp (π : Equiv.Perm (Fin n)) :
      inner ℂ (reindexScalar g (n+1) (ARM.fixZero n π) v) u = inner ℂ v u := by
    change inner ℂ (permutationCLM g (ARM.fixZero n π) v) u = _
    calc
      _ = inner ℂ (permutationCLM g (ARM.fixZero n π) v)
          (permutationCLM g (ARM.fixZero n π) u) := congrArg (inner ℂ _) (hu π).symm
      _ = _ := inner_permutationCLM g _ v u
  rw [oldAverage_apply, inner_smul_left, sum_inner]
  simp only [hp, map_inv₀, map_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Testing only invariant jets already implies the full labelled weak equation. -/
theorem distinguished_weak_labelled (g : Geometry) (r : ℝ) (n : ℕ)
    (u : Jet g (n+1)) (hu : u ∈ distinguishedDomain g r n) (E : ℝ)
    (hw : ∀ v ∈ distinguishedDomain g r n,
      formPair (fun _ => 0) v u = (E : ℂ) * inner ℂ v.1 u.1) :
    ∀ v ∈ formDomain g r (n+1) univ false,
      formPair (fun _ => 0) v u = (E : ℂ) * inner ℂ v.1 u.1 := by
  intro v hv
  have hz (v u : Jet g (n+1)) : formPair (fun _ => 0) v u = kineticInner v u := by
    simp [formPair, particleSum, kineticInner]
  have hh := hw (oldAverageJet g n v) (oldAverageJet_mem g r n hv)
  rw [hz, oldAverageJet_pair g r n v u hu, oldAverageJet_fst,
    oldAverage_inner g n v.1 u.1
      (fun π => (ARM11.oldLabel_invariant_iff u.1 π).mp (hu.2 π))] at hh
  rwa [hz]

end SFLean.Full.W.RESID315

module

public import SFLean.W.RESID402S.Families
public import SFLean.W.RESID302.Carrier
public import SFLean.W.ACAL28.Averaging

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402S
open Thermal.Energy Contrib.CFD23 Contrib.RESID303

def labelledForm (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (Jet g j) :=
  THW005.domainSubmodule g r j univ false

theorem labelled_carrier_eq (g : Geometry) (r : ℝ) (j : ℕ) :
    (energyCarrier (labelledForm g r j) : Set (Scalar g j)) = scalarCarrier g r j false := rfl

theorem carrier_mono {g : Geometry} {j : ℕ} {D E : Submodule ℂ (Jet g j)} (h : D ≤ E) :
    energyCarrier D ≤ energyCarrier E :=
  Submodule.topologicalClosure_mono (Submodule.map_mono h)

theorem projected_le_labelled (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    projectedForm g r n b ≤ labelledForm g r (n+1) := by
  cases b
  · exact fun _ h => h.1
  · exact bosonicDomain_subset_labelled g r (n+1) univ

def ProjectedInvariant (g : Geometry) (n : ℕ) : Bool → Scalar g (n+1) → Prop
  | false, f => ∀ π : Equiv.Perm (Fin n),
      THW079.permutationCLM g (ARM.fixZero n π) f = f
  | true, f => ∀ π : Equiv.Perm (Fin (n+1)), THW079.permutationCLM g π f = f

theorem projected_invariant (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool)
    {f : Scalar g (n+1)} (hf : f ∈ energyCarrier (projectedForm g r n b)) :
    ProjectedInvariant g n b f := by
  cases b
  · intro π
    change f ∈ {v | THW079.permutationCLM g (ARM.fixZero n π) v = v}
    apply closure_minimal (s := (projectedForm g r n false).map
      (LinearMap.fst ℂ _ _)) ?_ ?_ hf
    · rintro _ ⟨u, hu, rfl⟩
      exact (ARM11.oldLabel_invariant_iff _ π).mp (hu.2 π)
    · exact isClosed_eq (THW079.permutationCLM g (ARM.fixZero n π)).continuous continuous_id
  · intro π
    change f ∈ {v | THW079.permutationCLM g π v = v}
    apply closure_minimal (s := (projectedForm g r n true).map
      (LinearMap.fst ℂ _ _)) ?_ ?_ hf
    · rintro _ ⟨u, hu, rfl⟩
      exact THW079.scalar_permutation_invariant g r (n+1) univ u hu π
    · exact isClosed_eq (THW079.permutationCLM g π).continuous continuous_id

theorem invariant_mem_projected (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool)
    {f : Scalar g (n+1)} (hf : f ∈ energyCarrier (labelledForm g r (n+1)))
    (hi : ProjectedInvariant g n b f) : f ∈ energyCarrier (projectedForm g r n b) := by
  cases b
  · dsimp only [ProjectedInvariant] at hi
    have he : RESID302.oldAverage g n f = f := by
      rw [RESID302.oldAverage_apply]
      simp only [hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
    rw [← he]
    exact RESID302.oldAverage_carrier g r n hf
  · have he : THW018.symmetrizeScalar g (n+1) f = f :=
      THW018.symmetrizeScalar_fixed g (n+1) f
        ((THW018.symmetric_iff_reindexScalar g (n+1) f).mpr hi)
    rw [← he]
    exact RESID302.fullAverage_carrier g r n hf

theorem projected_scalar_lift (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool)
    (f : energyCarrier (projectedForm g r n b))
    (h : ∃ u ∈ labelledForm g r (n+1), u.1 = (f : Scalar g (n+1))) :
    ∃ u ∈ projectedForm g r n b, u.1 = (f : Scalar g (n+1)) := by
  obtain ⟨u, hu, hs⟩ := h
  have hi := projected_invariant g r n b f.property
  cases b
  · refine ⟨u, ⟨hu, ?_⟩, hs⟩
    intro π
    apply (ARM11.oldLabel_invariant_iff _ π).mpr
    rw [hs]
    exact hi π
  · let v := (Fintype.card (Equiv.Perm (Fin (n+1))) : ℂ)⁻¹ •
      ACAL28.sumPermutationJet g (n+1) u
    refine ⟨v, (THW005.domainSubmodule g r (n+1) univ true).smul_mem _
      (ACAL28.sumPermutationJet_domain g r (n+1) hu), ?_⟩
    change (Fintype.card (Equiv.Perm (Fin (n+1))) : ℂ)⁻¹ •
      (ACAL28.sumPermutationJet g (n+1) u).1 = _
    rw [ACAL28.sumPermutationJet_fst, hs]
    change ∀ π : Equiv.Perm (Fin (n+1)),
      THW079.permutationCLM g π (f : Scalar g (n+1)) = f at hi
    simp only [hi, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

end SFLean.Full.W.RESID402S

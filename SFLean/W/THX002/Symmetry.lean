module

public import SFLean.Full.Thermal.Energy.EntropyInterface
public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX002

open SFLean.Full.Thermal.Energy

theorem formDomain_scalar_reindex {g : Geometry} {r : ℝ} {j : ℕ}
    {u : Jet g j} (hu : u ∈ formDomain g r j univ true)
    (π : Equiv.Perm (Fin j)) : THW018.reindexScalar g j π u.1 = u.1 := by
  have hc : IsClosed {v : Jet g j | THW018.reindexScalar g j π v.1 = v.1} :=
    isClosed_eq ((THW018.reindexScalar g j π).continuous.comp continuous_fst)
      continuous_fst
  apply hc.closure_subset_iff.mpr _ hu
  intro v hv
  exact (THW018.symmetric_iff_reindexScalar g j v.1).mp
    ((THW018.smoothCore_scalar_mem_physical g r j true hv).2 rfl) π

theorem formDomain_scalar_permute {g : Geometry} {r : ℝ} {j : ℕ}
    {u : Jet g j} (hu : u ∈ formDomain g r j univ true)
    (π : Equiv.Perm (Fin j)) :
    (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g j] u.1 := by
  have h := THW018.reindexScalar_ae g j π u.1
  rw [formDomain_scalar_reindex hu π] at h
  exact h.symm

theorem state_vector_permute {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (π : Equiv.Perm (Fin j)) :
    ∀ᵐ X ∂configLaw g j, ∀ k, 0 < σ.weight k →
      (σ.vector k).1 (fun i => X (π i)) = (σ.vector k).1 X := by
  apply ae_all_iff.mpr
  intro k
  by_cases hk : 0 < σ.weight k
  · exact (formDomain_scalar_permute (hσ.2.2.1 k hk).1 π).mono (fun X hX _ => hX)
  · exact Filter.Eventually.of_forall (fun X hX => (hk hX).elim)

theorem stateKernel_permute {g : Geometry} {r : ℝ} {j : ℕ} {σ : State g j}
    (hσ : stateValid r univ σ) (π τ : Equiv.Perm (Fin j)) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ (fun i => X (π i)) (fun i => Y (τ i)) = stateKernel σ X Y := by
  filter_upwards [state_vector_permute hσ π] with X hX
  filter_upwards [state_vector_permute hσ τ] with Y hY
  apply tsum_congr
  intro k
  by_cases hk : 0 < σ.weight k
  · rw [hX k hk, hY k hk]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp [hz]

end SFLean.Full.W.THX002

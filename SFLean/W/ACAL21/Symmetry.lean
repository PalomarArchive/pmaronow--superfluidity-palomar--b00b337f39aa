module

public import SFLean.Full.Contrib.ACAL21.Coordinates
public import SFLean.W.THW016.EntropySums

@[expose] public section

noncomputable section
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL21
open Thermal.Energy

/-- Simultaneous permutation of both test vectors preserves a bosonic state pair. -/
theorem statePair_reindex {g : Geometry} {j : ℕ} {r : ℝ} {σ : State g j}
    (hσ : stateValid r Set.univ σ) (π : Equiv.Perm (Fin j)) (u v : Scalar g j) :
    statePair σ (THW018.reindexScalar g j π u) (THW018.reindexScalar g j π v) =
      statePair σ u v := by
  apply tsum_congr
  intro k
  by_cases hk : 0 < σ.weight k
  · have hv := THX002.formDomain_scalar_reindex (hσ.2.2.1 k hk).1 π
    have hleft : inner ℂ (THW018.reindexScalar g j π u) (σ.vector k).1 =
        inner ℂ u (σ.vector k).1 := by
      calc
        _ = inner ℂ (THW018.reindexScalar g j π u)
            (THW018.reindexScalar g j π (σ.vector k).1) := by rw [hv]
        _ = _ := (THW018.reindexScalar g j π).inner_map_map _ _
    have hright : inner ℂ (σ.vector k).1 (THW018.reindexScalar g j π v) =
        inner ℂ (σ.vector k).1 v := by
      calc
        _ = inner ℂ (THW018.reindexScalar g j π (σ.vector k).1)
            (THW018.reindexScalar g j π v) := by rw [hv]
        _ = _ := (THW018.reindexScalar g j π).inner_map_map _ _
    rw [hleft, hright]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp [hz]

end SFLean.Full.W.ACAL21

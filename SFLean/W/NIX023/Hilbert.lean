module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Completeness

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace SFLean.Full.W.NIX023

theorem bounded_preimage_limit {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (S : E →L[ℝ] F) (u : ℕ → E) (v : F) (C : ℝ)
    (hb : ∀ i, ‖u i‖ ≤ C) (hv : Tendsto (fun i => S (u i)) atTop (𝓝 v)) :
    ∃ w : E, S w = v := by
  let K : Set (E → ℝ) := ((↑) : (E →L[ℝ] ℝ) → E → ℝ) '' Metric.closedBall 0 C
  let U : ℕ → E → ℝ := fun i => InnerProductSpace.toDual ℝ E (u i)
  have hK : IsCompact K := ContinuousLinearMap.isCompact_image_coe_closedBall 0 C
  have hU : ∀ i, U i ∈ K := by
    intro i
    refine ⟨InnerProductSpace.toDual ℝ E (u i), ?_, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((InnerProductSpace.toDual ℝ E).norm_map _ ▸ hb i)
  obtain ⟨l, ⟨ℓ, _, rfl⟩, hl⟩ :=
    hK.exists_mapClusterPt (f := atTop) (u := U)
      (tendsto_principal.mpr (Eventually.of_forall hU))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ?_⟩
  apply ext_inner_right ℝ
  intro y
  have ht : Tendsto (fun i => U i (S.adjoint y)) atTop (𝓝 (inner ℝ v y)) := by
    simpa only [U, InnerProductSpace.toDual_apply_apply, S.adjoint_inner_right] using
      hv.inner (tendsto_const_nhds (x := y))
  have hmap : Tendsto (fun f : E → ℝ => f (S.adjoint y)) (map U atTop)
      (𝓝 (inner ℝ v y)) := by
    exact ht
  have he : ℓ (S.adjoint y) = inner ℝ v y :=
    eq_of_nhds_neBot (hl.map (continuous_apply (S.adjoint y)).continuousAt hmap)
  rw [← S.adjoint_inner_right, InnerProductSpace.toDual_symm_apply]
  exact he

end SFLean.Full.W.NIX023

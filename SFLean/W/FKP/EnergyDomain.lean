module

public import SFLean.W.FKP.Assembly
public import OAI.Analysis.HardSphere.Geometry.GraphLiftHeatBound

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.FKP

open SFLean.Full.Contrib.FKP SFLean.Full.Contrib.CC01.CFK
open SFLean.Full.W.CC01.CFK
attribute [local instance] formComplete

/-- Dense scalar embeddings have dense shift-one form resolvents. -/
theorem denseRange_self_comp_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (hd : DenseRange A) : DenseRange (A.comp A.adjoint) := by
  change Dense ((A.comp A.adjoint).range : Set F)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have hker : A.adjoint.ker = ⊥ := by
    rw [← A.orthogonal_range, ← Submodule.orthogonal_closure]
    have he : A.range.topologicalClosure = ⊤ :=
      Submodule.dense_iff_topologicalClosure_eq_top.mp hd
    rw [he, Submodule.top_orthogonal_eq_bot]
  have hr : (A.comp A.adjoint).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.ker_self_comp_adjoint, hker]
  rw [hr, Submodule.bot_orthogonal_eq_top]

/-- The existing form-resolvent identification recovers the full energy-domain inclusion. -/
theorem killedEnergyDomain_of_laplaceResolvent (hR : ContainerLaplaceResolventStatement) :
    ContainerKilledEnergyDomainStatement := by
  intro N hN U a hU hb ha hne g hg
  obtain ⟨C, _, hbound⟩ := hg
  rcases subsingleton_or_nontrivial (containerSpace N U a) with hs | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  let J := formEmbedding N U a
  have hd : DenseRange (J.comp J.adjoint) :=
    denseRange_self_comp_adjoint J (formEmbedding_dense N U a)
  obtain ⟨u, hu, _⟩ := OAI.HardSphere.exists_graph_lift_of_heat_bound J
    (formEmbedding_norm_le N U a) hd g C (by
      intro n
      change (generatorTime n)⁻¹ * (‖g‖ ^ 2 -
        (inner ℂ g (resolventHeat N U a (generatorTime n) g)).re) ≤ C
      rw [← transition_eq_resolventHeat clampedContinuity_holds hR N hN U a hU hb ha hne
        (generatorTime n) (generatorTime_pos n)]
      calc
        _ ≤ (generatorTime n)⁻¹ * (C * generatorTime n) :=
          mul_le_mul_of_nonneg_left (hbound (generatorTime n) (generatorTime_pos n)
            (generatorTime_le_one n)) (inv_nonneg.mpr (generatorTime_pos n).le)
        _ = C := by field_simp [(generatorTime_pos n).ne'])
  exact ⟨u, hu⟩

/-- Restricting the lift to smooth input does not leave a weaker global foundation. -/
theorem killedEnergyDomain_iff_coreLaplaceLift :
    ContainerKilledEnergyDomainStatement ↔ ContainerCoreLaplaceLiftStatement :=
  ⟨coreLaplaceLift_of_killedEnergyDomain, fun hlift =>
    killedEnergyDomain_of_laplaceResolvent
      (laplaceResolvent_of_coreLift_and_weakGenerator hlift smoothWeakGenerator_holds)⟩

/-- The capacity-free route closes the exact CC01 energy-domain node as well as S01. -/
theorem killedEnergyDomain_of_free_and_inner
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (hexh : ContainerInnerExhaustionStatement)
    (hconv : ContainerInnerLaplaceConvergenceStatement) : ContainerKilledEnergyDomainStatement :=
  killedEnergyDomain_of_laplaceResolvent
    (laplaceResolvent_of_free_and_inner hfree hcmp hexh hconv)

end SFLean.Full.W.FKP

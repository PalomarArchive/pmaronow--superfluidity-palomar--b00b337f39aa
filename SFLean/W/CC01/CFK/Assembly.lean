module

public import SFLean.W.CC01.CFK.Continuity
public import SFLean.W.CC01.CFK.Spectral
public import SFLean.W.CC01.CFK.Laplace
public import SFLean.W.CC01.CDT.SpectralTrace

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem ContainerSemigroupStatement_holds : ContainerSemigroupStatement := by
  intro N _ U a hU hb _ _ s t hs ht
  exact transition_add N U a hU hb s t hs ht

theorem ContainerSelfAdjointStatement_holds : ContainerSelfAdjointStatement := by
  intro N _ U a hU hb _ _ t
  exact transition_selfAdjoint N U a hU hb t

theorem ContainerContractionStatement_holds : ContainerContractionStatement := by
  intro N _ U a hU hb _ _ t ht f
  exact transition_contraction N U a hU hb t ht f

theorem transition_eq_resolventHeat
    (hc : ContainerClampedContinuityStatement)
    (hR : ContainerLaplaceResolventStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t) :
    transition N U a hU hb t = resolventHeat N U a t := by
  rcases subsingleton_or_nontrivial (containerSpace N U a) with h | h
  · exact Subsingleton.elim _ _
  exact OAI.HardSphere.semigroup_eq_heat (transition N U a hU hb)
    (transition_add N U a hU hb) (hc N hN U a hU hb ha hne)
    (transition_contraction N U a hU hb) (transition_selfAdjoint N U a hU hb)
    (formResolvent N U a) (formResolvent_positive N U a) (formResolvent_norm_le N U a)
    (hR N hN U a hU hb ha hne) ht

theorem containerHeatKernel_of_clamped
    (hc : ContainerClampedContinuityStatement)
    (hR : ContainerLaplaceResolventStatement) : Fix2.OP.ContainerHeatKernelStatementV2 := by
  intro N hN U a hU hb ha hne t ht f g
  refine ⟨F2OP008.containerKernel_pairing_integrable N U a hU hb t ht f g, ?_⟩
  rw [← resolventHeat_eq_heatOperator N hN U a hU hb ha hne t ht f]
  change inner ℂ g (resolventHeat N U a t f) = _
  rw [← transition_eq_resolventHeat hc hR N hN U a hU hb ha hne t ht]
  exact transition_pairing N U a hU hb t ht f g

theorem containerHeatKernel_of_leaves
    (hz : ContainerZeroContinuityStatement) (hR : ContainerLaplaceResolventStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_clamped (clampedContinuity_of_zero hz) hR

theorem containerHeatKernel_of_variational_leaves
    (hz : ContainerZeroContinuityStatement) (hw : ContainerLaplaceWeakStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_leaves hz (laplaceResolvent_of_weak hw)

theorem containerEigenfunctions_of_leaves
    (hz : ContainerZeroContinuityStatement)
    (hR : ContainerLaplaceResolventStatement) :
    Contrib.CC01.CDT.ContainerEigenfunctionKernelStatement :=
  CDT.eigenfunctions_of_heatKernel (containerHeatKernel_of_leaves hz hR)

theorem containerTraceIdentity_of_leaves
    (hz : ContainerZeroContinuityStatement)
    (hR : ContainerLaplaceResolventStatement) : Fix2.OP.ContainerBoseTraceIdentityStatementV2 :=
  CDT.traceIdentity_of_heatKernel (containerHeatKernel_of_leaves hz hR)

end SFLean.Full.W.CC01.CFK

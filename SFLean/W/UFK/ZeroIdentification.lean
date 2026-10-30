module

public import SFLean.Full.Contrib.UFK.ZeroIdentification
public import SFLean.W.UFK.PeriodicZeroEvolution

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK Contrib.BHYP Contrib.HFKA

theorem SmoothWeakGeneratorStatement_of_leaves
    (hf : EuclideanFreeGeneratorStatement) (he : EuclideanExitGeneratorErrorStatement) :
    Contrib.HFKA02.SmoothWeakGeneratorStatement := by
  intro ι _ _ G hG hb P hP v hv u
  have h₁ := he ι G hG hb P hP v hv u
  have h₂ := (hf ι G hG hb v hv u).2
  simpa only [zero_add, sub_add_cancel] using h₁.add h₂

theorem PeriodicHeatKernelIdentityStatement_of_leaves
    (hp : PeriodicZeroPairingStatement) (ha : PeriodicZeroCompositionStatement)
    (hc : PeriodicZeroContinuityStatement) (hs : PeriodicZeroSymmetryStatement)
    (hn : PeriodicZeroGrowthStatement) (hl : PeriodicLaplaceLiftStatement)
    (hw : PeriodicLaplaceWeakStatement) :
    Contrib.HFKA06.PeriodicHeatKernelIdentityStatement := by
  intro ι _ _ L κ hκ G hG t ht f g
  obtain ⟨P, hpair, hP, hz⟩ := PeriodicZero_of_leaves hp ha hc hs hn ι L κ hκ G hG
  let := HFKA06.weightedCore_complete ι L κ hκ G
  have hR (f : Operators.physicalSpace (periodicFormDomain ι L G)) :
      OAI.HardSphere.semigroupLaplace P f = HFKA06.formResolvent ι L κ hκ G f := by
    obtain ⟨u, hu⟩ := hl ι L κ hκ G hG P hpair hP f
    have hu' : u = (HFKA06.formEmbedding ι L κ G).adjoint f := by
      apply ext_inner_left ℂ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hw ι L κ hκ G hG P hpair hP f u hu v
    rw [← hu, hu']
    rfl
  have hself (s : ℝ) : IsSelfAdjoint (P s) := by
    by_cases hs : 0 ≤ s
    · exact hP.2.2.2.1 s hs
    · rw [hz s (le_of_not_ge hs)]
      simpa only [hP.1] using hP.2.2.2.1 0 (le_refl 0)
  have hnorm (s : ℝ) (hs : 0 ≤ s)
      (f : Operators.physicalSpace (periodicFormDomain ι L G)) : ‖P s f‖ ≤ ‖f‖ := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using hP.2.2.2.2 s hs f
  have he : P t = HFKA06.formHeat ι L κ hκ G t := by
    rcases subsingleton_or_nontrivial (Operators.physicalSpace (periodicFormDomain ι L G)) with h | h
    · exact Subsingleton.elim _ _
    · have h := OAI.HardSphere.semigroup_eq_heat P hP.2.1 hP.2.2.1 hnorm hself
        (HFKA06.formResolvent ι L κ hκ G)
        (HFKA06.formResolvent_positive ι L κ hκ G)
        (HFKA06.formResolvent_norm_le ι L κ hκ G) hR ht
      simpa only [HFKA06.formHeat, OAI.HardSphere.regularHeat_pos _ ht] using h
  rw [← he]
  exact (hpair t ht f g).2

end SFLean.Full.W.UFK

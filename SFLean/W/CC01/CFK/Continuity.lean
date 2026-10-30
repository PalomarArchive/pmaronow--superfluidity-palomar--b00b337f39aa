module

public import SFLean.Full.Contrib.CC01.CFK.Leaves
public import SFLean.W.CC01.CFK.Contraction

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem transition_clamp (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) :
    transition N U a hU hb (max 0 t) = transition N U a hU hb t := by
  by_cases ht : 0 < t
  · rw [max_eq_right ht.le]
  · rw [max_eq_left (le_of_not_gt ht), transition_zero]
    simp only [transition, dite_eq_right ht]

theorem clampedContinuity_of_zero (hz : ContainerZeroContinuityStatement) :
    ContainerClampedContinuityStatement := by
  intro N hN U a hU hb ha hne f
  apply OAI.HardSphere.semigroup_clamped_continuous (transition N U a hU hb)
    (transition_add N U a hU hb) (transition_contraction N U a hU hb)
  intro g
  simpa only [transition_zero, one_apply_eq_self] using
    hz N hN U a hU hb ha hne g

theorem zeroContinuity_of_clamped (hc : ContainerClampedContinuityStatement) :
    ContainerZeroContinuityStatement := by
  intro N hN U a hU hb ha hne f
  have h := (hc N hN U a hU hb ha hne f).continuousAt.tendsto (x := 0)
  simpa only [transition_clamp, max_self, transition_zero,
    one_apply_eq_self] using h

theorem continuity_iff_zero :
    ContainerClampedContinuityStatement ↔ ContainerZeroContinuityStatement :=
  ⟨zeroContinuity_of_clamped, clampedContinuity_of_zero⟩

theorem laplace_integrable (hz : ContainerZeroContinuityStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a) :
    IntegrableOn (OAI.HardSphere.laplaceIntegrand (transition N U a hU hb) f)
      (Ioi (0 : ℝ)) realLebesgue := by
  exact OAI.HardSphere.laplaceIntegrand_integrable _
    (clampedContinuity_of_zero hz N hN U a hU hb ha hne)
    (transition_contraction N U a hU hb) f 0

end SFLean.Full.W.CC01.CFK

module

public import SFLean.W.WSFK01.L2
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

def regroup (N : ℕ) : (Direction N → ℝ) ≃L[ℝ] (Fin N → R3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => WithLp.toLp 2 (fun c => x (i,c))
      invFun := fun y p => y p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem regroup_single (N : ℕ) (p : Direction N) :
    regroup N (Pi.single p 1) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) := by
  classical
  ext i c
  change (Pi.single p (1 : ℝ) : Direction N → ℝ) (i,c) =
    ((Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) : Fin N → R3) i) c
  by_cases hi : i = p.1
  · subst i
    by_cases hc : c = p.2
    · subst c
      simp
    · have hp : (p.1, c) ≠ p := fun h => hc (congrArg Prod.snd h)
      simp [hc, hp]
  · have hp : (i,c) ≠ p := fun h => hi (congrArg Prod.fst h)
    simp [hi, hp]

theorem flat_lift_eq {N : ℕ} {L : Length} (f : Defs.Paths.Configuration N L → ℂ) :
    (fun y => f ((flatten N L).symm (Contrib.BHYP.periodicProject (Direction N) L y))) =
      (fun y : Fin N → R3 => f (fun i => (torusCharts L).project (y i))) ∘ regroup N := rfl

theorem sector_lift_eq {N : ℕ} {L : Length}
    (f : Contrib.BHYP.Periodic (Direction N) L → ℂ) :
    (fun y : Fin N → R3 => f (flatten N L (fun i => (torusCharts L).project (y i)))) =
      (fun y => f (Contrib.BHYP.periodicProject (Direction N) L y)) ∘ (regroup N).symm := rfl

theorem flat_smooth {N : ℕ} {L : Length} (f : Defs.Paths.Configuration N L → ℂ)
    (hf : ContDiff ℝ ∞ (fun y : Fin N → R3 => f (fun i => (torusCharts L).project (y i)))) :
    ContDiff ℝ ∞ (fun y =>
      f ((flatten N L).symm (Contrib.BHYP.periodicProject (Direction N) L y))) := by
  rw [flat_lift_eq]
  exact hf.comp (regroup N).contDiff

theorem sector_smooth {N : ℕ} {L : Length}
    (f : Contrib.BHYP.Periodic (Direction N) L → ℂ)
    (hf : ContDiff ℝ ∞ (fun y => f (Contrib.BHYP.periodicProject (Direction N) L y))) :
    ContDiff ℝ ∞ (fun y : Fin N → R3 =>
      f (flatten N L (fun i => (torusCharts L).project (y i)))) := by
  rw [sector_lift_eq]
  exact hf.comp (regroup N).symm.contDiff

theorem periodicDerivative_flatten {N : ℕ} {L : Length}
    (f : Defs.Paths.Configuration N L → ℂ)
    (hf : ContDiff ℝ ∞ (fun y : Fin N → R3 => f (fun i => (torusCharts L).project (y i))))
    (p : Direction N) (x : Defs.Paths.Configuration N L) :
    Contrib.BHYP.periodicDerivative (Direction N) L (fun y => f ((flatten N L).symm y))
      p (flatten N L x) = Fix2.SAND.liftedDerivative (torusCharts L) f p x := by
  unfold Contrib.BHYP.periodicDerivative Fix2.SAND.liftedDerivative
  rw [flat_lift_eq, fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (regroup N).differentiableAt]
  rw [(regroup N).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hb : (regroup N).toContinuousLinearMap (Pi.single p 1) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) := regroup_single N p
  rw [hb]
  rfl

theorem liftedDerivative_zero_outside {N : ℕ} {L : Length}
    (f : Defs.Paths.Configuration N L → ℂ) (p : Direction N)
    (x : Defs.Paths.Configuration N L) (hx : x ∉ tsupport f) :
    Fix2.SAND.liftedDerivative (torusCharts L) f p x = 0 := by
  have hproj : Continuous (fun y : Fin N → R3 =>
      fun i => (torusCharts L).project (y i)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro c
    exact (AddCircle.continuous_mk' L.val).comp
      ((PiLp.continuous_apply 2 _ c).comp (continuous_apply i))
  have hrep : (fun i => (torusCharts L).project ((torusCharts L).representative (x i))) = x := by
    ext i c
    exact (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0).left_inv (x i c)
  unfold Fix2.SAND.liftedDerivative
  rw [fderiv_of_notMem_tsupport ℝ]
  · rfl
  · intro h
    apply hx
    have hm := tsupport_comp_subset_preimage f hproj h
    simpa only [mem_preimage, hrep] using hm

end SFLean.Full.W.WSFK01

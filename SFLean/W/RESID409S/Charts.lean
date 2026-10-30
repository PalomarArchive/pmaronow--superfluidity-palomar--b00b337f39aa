module

public import SFLean.W.RESID307.Geometry
public import SFLean.W.RESID409.Geometry
public import SFLean.W.RESID5.LocalChart
public import SFLean.W.WSFK01.Derivatives
public import SFLean.W.THW003.Identification

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID409S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem geometric_realization (q : SUPT.Job) (J : ℕ) :
    Fix2.SAND.GeometricRealization (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) :=
  RESID409.labelled_geometric_realization RESID5.LabelledLocalChartStatement_holds q J

theorem native_lift_smooth (q : SUPT.Job) (J : ℕ)
    (f : Defs.Paths.Configuration J (SUPT.length q) → ℂ)
    (hf : ContDiff ℝ ∞ (fun y : Defs.Paths.Start J =>
      f (fun i => (SUPT.torusCharts (SUPT.length q)).project (y i)))) :
    ContDiff ℝ ∞ (fun X : Config J =>
      f (OAI.HardSphere.project J (SUPT.length q) X)) := by
  exact hf.comp (RESID307.configurationChart J).contDiff

theorem quotient_lift_smooth (q : SUPT.Job) (J : ℕ)
    (f : Defs.Paths.Configuration J (SUPT.length q) → ℂ)
    (hf : ContDiff ℝ ∞ (fun X : Config J =>
      f (OAI.HardSphere.project J (SUPT.length q) X))) :
    ContDiff ℝ ∞ (fun y : Defs.Paths.Start J =>
      f (fun i => (SUPT.torusCharts (SUPT.length q)).project (y i))) := by
  exact hf.comp (RESID307.configurationChart J).symm.contDiff

theorem derivative_eq (q : SUPT.Job) (J : ℕ)
    (f : Defs.Paths.Configuration J (SUPT.length q) → ℂ)
    (hf : ContDiff ℝ ∞ (fun y : Defs.Paths.Start J =>
      f (fun i => (SUPT.torusCharts (SUPT.length q)).project (y i))))
    (p : Direction J) :
    Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) f p =
      OAI.HardSphere.coordDerivative J (SUPT.length q) f p := by
  funext x
  let F := fun y : Defs.Paths.Start J =>
    f (fun i => (SUPT.torusCharts (SUPT.length q)).project (y i))
  have he : (fun X : Config J => f (OAI.HardSphere.project J (SUPT.length q) X)) =
      F ∘ RESID307.configurationChart J := rfl
  unfold OAI.HardSphere.coordDerivative
  rw [he, fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (RESID307.configurationChart J).differentiableAt,
    (RESID307.configurationChart J).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show (RESID307.configurationChart J).toContinuousLinearMap
      (Pi.single p.1 (Pi.single p.2 1)) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) from
    RESID307.configurationChart_single J p]
  rfl

theorem allowed_eq_donor (q : SUPT.Job) (J : ℕ) :
    Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) =
      OAI.HardSphere.allowed J (SUPT.length q) (radius (energy q)) := by
  rw [labelledAllowed_eq]
  ext X
  constructor
  · intro h i k hik
    exact h i k (ne_of_lt hik)
  · intro h i k hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact h i k hlt
    · simpa only [Defs.Paths.torusDistance, OAI.HardSphere.torusDistance, dist_comm]
        using h k i hgt

end SFLean.Full.W.RESID409S

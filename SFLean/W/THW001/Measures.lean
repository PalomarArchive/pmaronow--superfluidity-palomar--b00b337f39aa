module

public import SFLean.Full.Thermal.Energy.Geometry
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.THW001
open SFLean.Full.Thermal.Energy

def ambientLaw (j : ℕ) : Measure (Config j) :=
  Measure.pi (fun _ => euclideanLaw)

theorem ambientLaw_haar (j : ℕ) : (ambientLaw j).IsAddHaarMeasure := by
  unfold ambientLaw euclideanLaw realLaw
  infer_instance

def integrationRegion (g : Geometry) (j : ℕ) : Set (Config j) :=
  match g with
  | .container _ => univ
  | .torus L => univ.pi (fun _ => univ.pi (fun _ => Ioo 0 L.val))

theorem integrationRegion_open (g : Geometry) (j : ℕ) :
    IsOpen (integrationRegion g j) := by
  cases g with
  | container U => exact isOpen_univ
  | torus L => exact isOpen_set_pi finite_univ (fun _ _ =>
      isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo))

theorem configLaw_locallyFinite (g : Geometry) (j : ℕ) :
    IsLocallyFiniteMeasure (configLaw g j) := by
  cases g <;> unfold configLaw pointLaw euclideanLaw realLaw <;> infer_instance

theorem configLaw_eq_restrict (g : Geometry) (j : ℕ) :
    configLaw g j = (ambientLaw j).restrict (integrationRegion g j) := by
  let _ : realLaw.IsAddHaarMeasure := by
    unfold realLaw
    infer_instance
  cases g <;> simp only [ambientLaw, integrationRegion, configLaw, pointLaw,
    euclideanLaw, Measure.restrict_pi_pi, restrict_Ioo_eq_restrict_Ico, Measure.restrict_univ]

end SFLean.Full.W.THW001

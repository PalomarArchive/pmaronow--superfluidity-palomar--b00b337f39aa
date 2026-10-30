module

public import SFLean.W.CRM10.Coordinates
public import SFLean.W.FOX008.KernelBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM10
open SFLean.Full.Defs

theorem vacuum_kernel (U : Set Operators.R3) (r : ℝ) (β : Paths.Duration)
    (X Y : Operators.Ambient 0) : Fix2.OP.containerKernelMass 0 U r β X Y = 1 := by
  have hs : Paths.containerSurvives 0 Fix2.OP.unitLength r U = univ := by
    ext x
    simp [Paths.containerSurvives, Paths.containerAllowed]
  simp [Fix2.OP.containerKernelMass, hs, FOX008.euclideanBridge_mass, Paths.endpointWeight]

theorem vacuum_diagonal (U : Set Operators.R3) (r : ℝ) (β : Paths.Duration) :
    (∫⁻ X, Fix2.OP.containerKernelMass 0 U r β X X ∂Operators.ambientLaw 0) = 1 := by
  simp_rw [vacuum_kernel]
  rw [← (flat_preserving (∅ : Set Thermal.Energy.Point) 0).lintegral_comp
    (measurable_const : Measurable (fun _ : Operators.Ambient 0 => (1 : ℝ≥0∞)))]
  simp [Thermal.Energy.configLaw]

end SFLean.Full.W.CRM10

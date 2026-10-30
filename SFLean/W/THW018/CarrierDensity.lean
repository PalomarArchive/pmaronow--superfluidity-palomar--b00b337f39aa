module

public import SFLean.W.THW018.ContainerDensity
public import SFLean.W.THW018.TorusDensity
public import SFLean.W.THW018.Symmetry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

theorem CarrierDensityStatement_holds : SFLean.Full.Thermal.Energy.CarrierDensityStatement := by
  intro g hg r j b
  apply Subset.antisymm (scalarCarrier_subset_physicalScalar g hg r j b)
  intro f hf
  have hlabel : f ∈ scalarCarrier g r j false := by
    cases g with
    | container U => exact container_labelled_density U hg r j hf.1
    | torus L => exact torus_labelled_density L r j hf.1
  cases b with
  | false => exact hlabel
  | true => exact symmetric_carrier_of_labelled g r j hlabel (hf.2 rfl)

end SFLean.Full.W.THW018

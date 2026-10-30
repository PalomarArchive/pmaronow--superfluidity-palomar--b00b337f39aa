module

public import SFLean.W.SLW031.Normalizer
public import SFLean.W.SLW031.Container

@[expose] public section

noncomputable section
open MeasureTheory

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

/-- Equation `eq:id-cut-density`, for both frozen physical models and every allowed slab length. -/
theorem CutDensityIntegralStatement_holds : SFLean.Full.Slabs.CutDensityIntegralStatement := by
  constructor
  · intro N L a hs β δ hle
    letI : IsFiniteMeasure (cutMeasure (torusGas N L a)) :=
      finite_physical_cutMeasure.1 N L a hs
    obtain ⟨hzero, hfinite⟩ := physical_normalizers.1 N L a hs β
    exact cutDensity_integral_of (torusGas N L a)
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).1.measurableSet
      (measurable_physical_kernelMass.1 N L a hs)
      (torus_composition N L a) (torus_trace N L a) β δ hle hzero hfinite
  · intro N L a Ω x₀ hs β δ hle
    letI : IsFiniteMeasure (cutMeasure (containerGas N L a Ω x₀)) :=
      finite_physical_cutMeasure.2 N L a Ω x₀ hs
    obtain ⟨hzero, hfinite⟩ := physical_normalizers.2 N L a Ω x₀ hs β
    exact cutDensity_integral_of (containerGas N L a Ω x₀)
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hs.2.2.1).1.measurableSet
      (measurable_physical_kernelMass.2 N L a Ω x₀ hs)
      (fun s t Y Z _ _ => container_composition N L a Ω x₀ hs.2.2.1 s t Y Z)
      (container_trace N L a Ω x₀ hs.2.2.1) β δ hle hzero hfinite

end SFLean.Full.W.SLW031

module

public import SFLean.Full.Contrib.ACAL.Dict
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.ACAL02
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

/-- The unnormalized zero-field spectral density on the native fundamental cell. -/
def nativeHeatDensity (q : SUPT.Job) (d : ThermalData (energyParameters q).geometry)
    (X : Config q.N) : ℝ≥0∞ :=
  ∑' k, heatWeight q.T.val
    (spectralLevel (energyParameters q).geometry (radius (energyParameters q))
      q.N (fun _ => 0) k) * ENNReal.ofReal (‖(d.eigenjet q.N (fun _ => 0) k).1 X‖ ^ 2)

/-- Local positive-time spectral expansion, before normalization or endpoint transport. -/
def HalfKernelExpansionStatement : Prop :=
  TorusJetDictionaryStatement → SUPT.ScalarFKStatement → SUPT.ProductTraceStatement →
  ∀ q : SUPT.Job, 100 ≤ q.K.val → parametersValid (energyParameters q) →
    ∀ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d →
      nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N →
      ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
        (∫⁻ Y, Paths.symmetrizedKernel q.N (SUPT.length q)
          (q.alpha / SUPT.density q) (SFLean.Full.Defs.Paths.halfDuration (betaOf q.T))
          (projectConfiguration q X) Y ^ 2 ∂Paths.torusLebesgue q.N (SUPT.length q)) =
        nativeHeatDensity q d X

end SFLean.Full.Contrib.ACAL02

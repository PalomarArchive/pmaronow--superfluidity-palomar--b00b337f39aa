module

public import SFLean.Full.Contrib.CCAL.Model
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.CCAL55
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Thermal.Energy

/-- The actual unnormalized zero-field density of the selected native basis. -/
def nativeHeatDensity (q : SUPC.Job) (d : ThermalData (energyParameters q).geometry)
    (X : Config q.N) : ℝ≥0∞ :=
  ∑' k, heatWeight q.T.val
    (spectralLevel (energyParameters q).geometry (radius (energyParameters q))
      q.N (fun _ => 0) k) * ENNReal.ofReal (‖(d.eigenjet q.N (fun _ => 0) k).1 X‖ ^ 2)

/-- One Bose average, on the ordered Euclidean configuration space. -/
def boseKernelMass (N : ℕ) (L : Defs.Paths.Length) (a : ℝ) (U : Set Defs.Paths.R3)
    (β : Defs.Paths.Duration) (X Y : Defs.Paths.Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    Defs.Paths.euclideanBridge N β X (fun i => Y (π i))
      (Defs.Paths.containerSurvives N L a U)

/-- Local spectral expansion of a positive-time split, before normalization. -/
def HalfKernelExpansionStatement : Prop :=
  ConfigurationLawStatement → ContainerJetDictionaryStatement →
  BHYP.FeynmanKacStatement → ∀ q : SUPC.Job, SUPC.ShapeRange q →
    parametersValid (energyParameters q) →
    ∀ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d →
      nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N →
      ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
        (∫⁻ Y, boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape
          (Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T))
          (configurationEquiv q.N X) Y ^ 2 ∂Defs.Paths.configurationLebesgue q.N) =
          nativeHeatDensity q d X

end SFLean.Full.Contrib.CCAL55

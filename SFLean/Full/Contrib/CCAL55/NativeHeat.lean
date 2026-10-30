module

public import SFLean.Full.Contrib.CCAL55.HeatDensity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.CCAL55
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Thermal.Energy

/-- The frozen real killed Bose kernel in the native coordinate chart. -/
def nativeKernel (q : SUPC.Job) (t : Defs.Paths.Duration) (X Y : Config q.N) : ℂ :=
  ((boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape t
    (configurationEquiv q.N X) (configurationEquiv q.N Y)).toReal : ℂ)

/-- Only the half-time action on each actual native weak eigenvector remains. -/
def NativeKernelEigenfunctionStatement : Prop :=
  ConfigurationLawStatement → ContainerJetDictionaryStatement →
  BHYP.FeynmanKacStatement → ∀ q : SUPC.Job, SUPC.ShapeRange q →
    parametersValid (energyParameters q) →
    ∀ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d →
      nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N →
      ∀ k, ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
        Integrable (fun Y =>
          nativeKernel q (Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T)) X Y *
            (d.eigenjet q.N (fun _ => 0) k).1 Y)
          (configLaw (energyParameters q).geometry q.N) ∧
        (∫ Y,
          nativeKernel q (Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T)) X Y *
            (d.eigenjet q.N (fun _ => 0) k).1 Y
            ∂configLaw (energyParameters q).geometry q.N) =
          (Real.exp (-(Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T)).val *
            (spectralLevel (energyParameters q).geometry (radius (energyParameters q))
              q.N (fun _ => 0) k).toReal) : ℂ) * (d.eigenjet q.N (fun _ => 0) k).1 X

end SFLean.Full.Contrib.CCAL55

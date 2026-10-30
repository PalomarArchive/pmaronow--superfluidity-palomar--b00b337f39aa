module

public import SFLean.Full.Contrib.CFD23.Residuals
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CFD23


open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy

/-- The H-FK action on a supplied ordered complete weak eigenfamily. -/
def P_Contrib_CFD23_ProjectedCoefficientsStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement →
    ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CFD.energy q) → ∀ n, 1 ≤ n →
      _root_.SFLean.Full.Thermal.Energy.nonzeroSector (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) (n+1) →
      ∀ b W, _root_.SFLean.Full.Thermal.Energy.boundedField W → ∀ a v,
        _root_.SFLean.Full.Contrib.CFD23.projectedSpectrum (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b W a v →
        (∀ X, _root_.MeasureTheory.MemLp (_root_.SFLean.Full.Contrib.CFD23.projectedHalfKernel (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b X)
          2 (_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1))) →
        ∀ k, ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1),
          ‖_root_.Inner.inner ℂ (_root_.SFLean.Full.Contrib.CFD23.projectedRow (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b X)
            (v k).1‖ ^ 2 =
            _root_.Real.exp (-a k/(2*(_root_.SFLean.Full.Contrib.CFD.energy q).T)) ^ 2 * ‖(v k).1 X‖ ^ 2

end SFLean.Full.Contrib.UFK

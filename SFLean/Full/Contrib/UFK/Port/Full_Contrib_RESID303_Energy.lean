module

public import SFLean.Full.Contrib.RESID303.Energy
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.RESID303


set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy

/-- The remaining coordinate, form, finite-projection and kernel transport.
This concerns every carrier vector and has no eigenfamily input. -/
def P_Contrib_RESID303_ProjectedEnergyTransportStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement →
    ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CFD.energy q) → ∀ n, 1 ≤ n →
      _root_.SFLean.Full.Thermal.Energy.nonzeroSector (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) (n+1) →
      ∀ b W, _root_.SFLean.Full.Thermal.Energy.boundedField W →
        ∃ (M : ℝ) (P : ℝ →
            _root_.SFLean.Full.Contrib.RESID303.energyCarrier (_root_.SFLean.Full.Contrib.CFD23.projectedForm (_root_.SFLean.Full.Contrib.CFD.energy q).geometry
              (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b) →L[ℂ]
            _root_.SFLean.Full.Contrib.RESID303.energyCarrier (_root_.SFLean.Full.Contrib.CFD23.projectedForm (_root_.SFLean.Full.Contrib.CFD.energy q).geometry
              (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b)),
          0 ≤ M ∧
          _root_.SFLean.Full.Contrib.RESID303.FormEnergyFamily (_root_.SFLean.Full.Contrib.CFD23.projectedForm (_root_.SFLean.Full.Contrib.CFD.energy q).geometry
            (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b) W P M ∧
          ((∀ X, _root_.MeasureTheory.MemLp (_root_.SFLean.Full.Contrib.CFD23.projectedHalfKernel (_root_.SFLean.Full.Contrib.CFD.energy q)
              (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b X)
              2 (_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1))) →
            ∀ f, ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1),
              ((P ((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) f :
                _root_.SFLean.Full.Contrib.RESID303.energyCarrier (_root_.SFLean.Full.Contrib.CFD23.projectedForm (_root_.SFLean.Full.Contrib.CFD.energy q).geometry
                  (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b)) :
                _root_.SFLean.Full.Thermal.Energy.Scalar (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1)) X =
              ∫ Y, _root_.SFLean.Full.Contrib.CFD23.projectedHalfKernel (_root_.SFLean.Full.Contrib.CFD.energy q)
                (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b X Y *
                  (f : _root_.SFLean.Full.Thermal.Energy.Scalar (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1)) Y
                ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1))

end SFLean.Full.Contrib.UFK

module

public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.ACAL42
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Equality of finite positive ensemble kernels determines their form energy. -/
def KernelEnsembleEnergyStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j (sigma rho : State g j),
    stateValid r univ sigma → finiteKinetic sigma →
    (∀ k, 0 ≤ rho.weight k) →
    (∀ k, 0 < rho.weight k → rho.vector k ∈ formDomain g r j univ true) →
    Summable (fun k => rho.weight k * ‖(rho.vector k).1‖ ^ 2) →
    finiteKinetic rho →
    (∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel sigma X Y = stateKernel rho X Y) →
    stateKinetic sigma = stateKinetic rho

/-- Equality of finite positive ensemble kernels determines their position laws. -/
def KernelEnsemblePositionStatement : Prop :=
  ∀ g r j (sigma rho : State g j), stateValid r univ sigma →
    (∀ k, 0 ≤ rho.weight k) →
    Summable (fun k => rho.weight k * ‖(rho.vector k).1‖ ^ 2) →
    (∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel sigma X Y = stateKernel rho X Y) →
    positionLaw sigma = positionLaw rho

/-- Evaluate the companion energy in the fixed physical minmax eigenbasis. -/
def CompanionEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.WeightedMinmaxHeatStatementV2 p →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G (hG : multiplierValid p.geometry p.N G) (tau : State p.geometry p.N),
      stateValid (radius p) univ tau → finiteKinetic tau →
      companionRelation p d G tau → 0 < tiltMoment p d G →
      HasSum (fun k => (gibbs p d p.N (fun _ => 0)).weight k *
        ((spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal *
          ‖SFLean.Full.W.THW076.expOnScalar hG (d.eigenjet p.N (fun _ => 0) k).1‖ ^ 2))
        (tiltMoment p d G * stateKinetic tau)

end SFLean.Full.Contrib.ACAL42

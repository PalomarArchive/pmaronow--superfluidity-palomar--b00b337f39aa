module

public import SFLean.Full.Contrib.ACAL42.TraceStatements

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.RESID213
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- The diagonal matrix element of the companion in a Gibbs eigenvector. -/
def CompanionDiagonalStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G (hG : multiplierValid p.geometry p.N G) (tau : State p.geometry p.N),
      stateValid (radius p) univ tau → companionRelation p d G tau →
      0 < tiltMoment p d G → ∀ k : ℕ,
      tiltMoment p d G *
          (statePair tau (d.eigenjet p.N (fun _ => 0) k).1
            (d.eigenjet p.N (fun _ => 0) k).1).re =
        (gibbs p d p.N (fun _ => 0)).weight k *
          ‖SFLean.Full.W.THW076.expOnScalar hG (d.eigenjet p.N (fun _ => 0) k).1‖ ^ 2

end SFLean.Full.Contrib.RESID213

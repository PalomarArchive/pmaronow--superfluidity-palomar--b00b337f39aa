module

public import SFLean.Full.Contrib.ACAL43.Dictionary

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.RESID214
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- The bounded measurable companion kernel evaluated on two Gibbs eigenvectors. -/
def CompanionEigenPairStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G : Config p.N → ℝ, Measurable G → symmetricReal p.N G →
      (range G).Finite →
    ∀ τ : State p.geometry p.N, stateValid (radius p) univ τ →
      companionRelation p d G τ → ∀ m n,
      statePair τ (d.eigenjet p.N (fun _ => 0) m).1
        (d.eigenjet p.N (fun _ => 0) n).1 =
      (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight m) : ℂ) *
      (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) *
      (∫ X, (Real.exp (2 * G X) : ℂ) *
        (star ((d.eigenjet p.N (fun _ => 0) m).1 X) *
          (d.eigenjet p.N (fun _ => 0) n).1 X) ∂configLaw p.geometry p.N) /
        (tiltMoment p d G : ℂ)

end SFLean.Full.Contrib.RESID214

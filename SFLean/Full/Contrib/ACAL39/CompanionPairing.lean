module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THW076.Multipliers
public import SFLean.W.THX002.StateEntropy

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.Contrib.ACAL39

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Identification of the integrated square-root sandwich with its matrix coefficients. -/
def CompanionPairingStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry),
    spectralStateValid (gibbs p d p.N (fun _ => 0)) →
    ∀ B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N,
      B.IsPositive →
      B ∘L B = SFLean.Full.W.THX002.stateOperator (gibbs p d p.N (fun _ => 0)) →
      (∀ u v : Scalar p.geometry p.N,
        Integrable (fun Z : Config p.N × Config p.N => star (u Z.1) *
          halfKernel (gibbs p d p.N (fun _ => 0)) Z.1 Z.2 * v Z.2)
          ((configLaw p.geometry p.N).prod (configLaw p.geometry p.N)) ∧
        inner ℂ u (B v) = ∫ Z : Config p.N × Config p.N, star (u Z.1) *
          halfKernel (gibbs p d p.N (fun _ => 0)) Z.1 Z.2 * v Z.2
          ∂((configLaw p.geometry p.N).prod (configLaw p.geometry p.N))) →
      ∀ G (hG : multiplierValid p.geometry p.N G), 0 < tiltMoment p d G →
        ∀ τ : State p.geometry p.N, spectralStateValid τ → companionRelation p d G τ →
          ∀ u v : Scalar p.geometry p.N,
            statePair τ u v = ((tiltMoment p d G : ℂ)⁻¹) *
              inner ℂ (SFLean.Full.W.THW076.expOnScalar hG (B u))
                (SFLean.Full.W.THW076.expOnScalar hG (B v))

end SFLean.Full.Contrib.ACAL39

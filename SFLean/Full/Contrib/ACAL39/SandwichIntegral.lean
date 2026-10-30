module

public import SFLean.W.ACAL39.KernelPair

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.Contrib.ACAL39

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Absolute pairing and composition of the actual half-kernel with a bounded multiplier. -/
def SandwichIntegralStatement : Prop :=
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
      ∀ G (hG : multiplierValid p.geometry p.N G),
        (∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
          Integrable (fun Z => halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
            (Real.exp (2 * G Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y)
            (configLaw p.geometry p.N)) ∧
        ∀ u v : Scalar p.geometry p.N,
          Integrable (fun Z : Config p.N × Config p.N => star (u Z.1) *
            SFLean.Full.W.ACAL39.sandwichKernel (gibbs p d p.N (fun _ => 0)) G Z.1 Z.2 *
              v Z.2) ((configLaw p.geometry p.N).prod (configLaw p.geometry p.N)) ∧
          (∫ Z : Config p.N × Config p.N, star (u Z.1) *
            SFLean.Full.W.ACAL39.sandwichKernel (gibbs p d p.N (fun _ => 0)) G Z.1 Z.2 *
              v Z.2 ∂((configLaw p.geometry p.N).prod (configLaw p.geometry p.N))) =
            inner ℂ (SFLean.Full.W.THW076.expOnScalar hG (B u))
              (SFLean.Full.W.THW076.expOnScalar hG (B v))

end SFLean.Full.Contrib.ACAL39

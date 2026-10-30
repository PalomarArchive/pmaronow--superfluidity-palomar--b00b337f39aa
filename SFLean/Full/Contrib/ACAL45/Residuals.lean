module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THX002.KernelPair
public import SFLean.Full.Entropy.Relative

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.Contrib.ACAL45
open SFLean.Full.Thermal.Energy

/-- Convergence of normalized positive spectral kernels implies convergence in trace distance. -/
def KernelTraceConvergenceStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (a : HilbertBasis ℕ ℂ (Scalar g j))
    (σ : State g j) (σs : ℕ → State g j),
    spectralStateValid σ → (∀ n, spectralStateValid (σs n)) →
    (∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Tendsto (fun n => stateKernel (σs n) X Y) atTop (𝓝 (stateKernel σ X Y))) →
    Tendsto (fun n => SFLean.Full.Entropy.traceDistance a
      (SFLean.Full.W.THX002.stateOperator (σs n))
      (SFLean.Full.W.THX002.stateOperator σ)) atTop (𝓝 0)

/-- The spectral relative entropy to the certified physical Gibbs state is its free-energy gap. -/
def PhysicalGibbsRelativeIdentityStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    ∀ (a : HilbertBasis ℕ ℂ (Scalar p.geometry p.N)) (σ : State p.geometry p.N),
      stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
      ∀ r : SFLean.Full.Entropy.RelativePair (Scalar p.geometry p.N), r.Valid a →
        r.first = SFLean.Full.W.THX002.stateOperator σ →
        r.second = SFLean.Full.W.THX002.stateOperator (gibbs p d p.N (fun _ => 0)) →
        r.value = ENNReal.ofReal
          ((functional p (fun _ => 0) σ - freeEnergy p p.N (fun _ => 0)) / p.T)

end SFLean.Full.Contrib.ACAL45

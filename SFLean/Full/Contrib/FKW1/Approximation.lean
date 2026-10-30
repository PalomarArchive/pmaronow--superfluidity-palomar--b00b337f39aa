module

public import SFLean.Full.Contrib.FKP.FreeEnergy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.Contrib.FKW1

/-- Gaussian increments of a specified function, before passage to an L2 class. -/
def gaussianIncrementEnergy (N : ℕ) (t : ℝ) (f : Ambient N → ℂ) : ℝ≥0∞ :=
  ∫⁻ X, ∫⁻ Z, ENNReal.ofReal
    (‖f (X + Real.sqrt (2 * t) • Z) - f X‖ ^ 2)
      ∂ProbabilityTheory.stdGaussian (Ambient N) ∂ambientLaw N

/-- Smoothing in L2 with both norm contraction and contraction of Gaussian increments. -/
def SmoothGaussianApproximationStatement : Prop :=
  ∀ (N : ℕ) (g : ContainerL2 N),
    (∀ σ : Equiv.Perm (Fin N),
      (fun X => g (ambientPermute σ X)) =ᵐ[ambientLaw N] g) →
    ∃ (f : ℕ → Ambient N → ℂ) (hm : ∀ k, MemLp (f k) 2 (ambientLaw N)),
      (∀ k, ContDiff ℝ ∞ (f k)) ∧
      (∀ k (σ : Equiv.Perm (Fin N)) X, f k (ambientPermute σ X) = f k X) ∧
      (∀ k, ‖(hm k).toLp (f k)‖ ≤ ‖g‖) ∧
      Tendsto (fun k => (hm k).toLp (f k)) atTop (𝓝 g) ∧
      ∀ k (t : ℝ), 0 < t →
        gaussianIncrementEnergy N t (f k) ≤ Contrib.FKP.freeIncrementEnergy N t g

/-- Smooth functions whose scalar and coordinate derivatives are L2 belong to the free core
closure. This is a whole-space cutoff statement. -/
def SmoothFreeJetClosureStatement : Prop :=
  ∀ (N : ℕ) (f : Ambient N → ℂ), ContDiff ℝ ∞ f →
    (∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) →
    ∀ (hm : MemLp f 2 (ambientLaw N))
      (hd : ∀ p, MemLp (ambientDerivative N f p) 2 (ambientLaw N)),
      makeJet (hm.toLp f) (fun p => (hd p).toLp (ambientDerivative N f p)) ∈
        containerFormDomain N Set.univ (-1)

end SFLean.Full.Contrib.FKW1

module

public import SFLean.Full.Contrib.CC01.Rot.Inputs

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

/-- The sole unproved part of the Gaussian Taylor node is its displayed limit. -/
def GaussianTaylorLimitStatement : Prop :=
  ∀ p, Regular p → ∀ f, Test p f →
    Tendsto (fun t : ℝ => t⁻¹ • (Operators.scalar (testJet p f) - quadraticApprox p t f))
      (𝓝[>] 0) (𝓝 (toL2 (Operators.torusLaw p.N p.M) (testHamiltonian p f)))

theorem gaussian_of_limit (hlimit : GaussianTaylorLimitStatement) : N12GaussianTaylorStatement := by
  intro _ _ p hp f hf
  exact ⟨MGX042.smooth_memLp hf.1, MGX042.testHamiltonian_memLp p hp.1 hf.1,
    hlimit p hp f hf⟩

theorem limit_of_gaussian (hgauss : N12GaussianTaylorStatement) : GaussianTaylorLimitStatement := by
  intro p hp f hf
  exact (hgauss MGX019.N7FreeMomentStatement_holds
    MGX020.N7EndpointOrthogonalityStatement_holds p hp f hf).2.2

theorem gaussian_iff_limit : N12GaussianTaylorStatement ↔ GaussianTaylorLimitStatement :=
  ⟨limit_of_gaussian, gaussian_of_limit⟩

end SFLean.Full.Contrib.CC01.Rot

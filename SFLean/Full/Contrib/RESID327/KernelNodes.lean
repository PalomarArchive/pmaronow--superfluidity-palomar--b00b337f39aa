module

public import SFLean.Full.Contrib.RESID222.HalfRows
public import SFLean.Full.Contrib.RESID220.KernelPairing

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID327
open SFLean.Full.Thermal.Energy

/-- A global square integral for the supplied representative in a nonzero
labelled sector. This is independent of permutation and column identities. -/
def LabelledKernelSquareStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ p : Parameters, parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
      (∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) →
      MemLp (fun Z : Config (n+1) × Config (n+1) =>
        (h.labelled (radius p) (n+1) W (p.T⁻¹/2) Z.1 Z.2 : ℂ))
        2 ((configLaw p.geometry (n+1)).prod (configLaw p.geometry (n+1)))

/-- Permuting both test vectors leaves the labelled spectral heat pairing
unchanged. This has no kernel representative or row regularity conclusion. -/
def LabelledSpectralPermutationStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ r j W,
    0 < r → 0 < j → boundedField W →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet g j),
      RESID220.LabelledEigenfamily g r j W a v →
      ∀ t : ℝ, 0 < t → ∀ π : Equiv.Perm (Fin j), ∀ u w : Scalar g j,
        (∑' k, (Real.exp (-t*a k) : ℂ) *
          inner ℂ (SFLean.Full.W.THW079.permutationCLM g π u) (v k).1 *
          inner ℂ (v k).1 (SFLean.Full.W.THW079.permutationCLM g π w)) =
        ∑' k, (Real.exp (-t*a k) : ℂ) *
          inner ℂ u (v k).1 * inner ℂ (v k).1 w

end SFLean.Full.Contrib.RESID327

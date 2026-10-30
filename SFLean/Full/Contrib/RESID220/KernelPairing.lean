module

public import SFLean.Full.Contrib.DEDUP12.TraceNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID220
open SFLean.Full.Thermal.Energy

/-- A full labelled weak eigenfamily, without a kernel or trace assertion. -/
def LabelledEigenfamily (g : Geometry) (r : ℝ) (j : ℕ) (W : Point → ℝ)
    (a : ℕ → ℝ) (v : ℕ → Jet g j) : Prop :=
  Monotone a ∧ Tendsto a atTop atTop ∧
  Orthonormal ℂ (fun k => (v k).1) ∧
  closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
    scalarCarrier g r j false ∧
  ∀ k, v k ∈ formDomain g r j univ false ∧
    ∀ u ∈ formDomain g r j univ false,
      formPair W u (v k) = (a k : ℂ) * inner ℂ u.1 (v k).1

/-- Absolute integral pairings for a specified spectral heat family.
Series convergence is proved separately from Bessel's inequality. -/
def PositiveHeatPairing (g : Geometry) (j : ℕ) (a : ℕ → ℝ) (v : ℕ → Jet g j)
    (K : ℝ → Config j → Config j → ℝ) : Prop :=
  ∀ t, 0 < t → Measurable (Function.uncurry (K t)) ∧
    (∀ X Y, 0 ≤ K t X Y) ∧
    ∀ u w : Scalar g j,
      Integrable (fun Z : Config j × Config j => star (u Z.1) *
        (K t Z.1 Z.2 : ℂ) * w Z.2) ((configLaw g j).prod (configLaw g j)) ∧
      (∫ Z : Config j × Config j, star (u Z.1) * (K t Z.1 Z.2 : ℂ) * w Z.2
        ∂((configLaw g j).prod (configLaw g j))) =
        ∑' k, (Real.exp (-t*a k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w

/-- Remaining torus kernel representation, for a supplied labelled basis.
The scalar FK input retains its original scope. -/
def TorusPositiveHeatKernelStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ L : OAI.HardSphere.Length,
    geometryValid (.torus L) → ∀ r j W, 0 < r → 0 < j → boundedField W →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet (.torus L) j),
      LabelledEigenfamily (.torus L) r j W a v →
        ∃ K, PositiveHeatPairing (.torus L) j a v K

/-- Remaining container kernel representation, for a supplied labelled basis.
Only the original scalar FK input is available to this construction. -/
def ContainerPositiveHeatKernelStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ U : Set Point, geometryValid (.container U) →
    ∀ r j W, 0 < r → 0 < j → boundedField W →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet (.container U) j),
      LabelledEigenfamily (.container U) r j W a v →
        ∃ K, PositiveHeatPairing (.container U) j a v K

end SFLean.Full.Contrib.RESID220

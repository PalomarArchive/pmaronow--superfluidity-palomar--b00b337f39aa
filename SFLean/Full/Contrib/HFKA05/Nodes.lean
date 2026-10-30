module

public import SFLean.Full.Contrib.HFKA.Nodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.HFKA05

open BHYP

variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι]

/-- Absolute kernel pairing on the existing closed scalar carrier. -/
def KernelPairingStatement (μ : Measure X)
    (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (K : Defs.Paths.Duration → X → X → ℂ)
    (P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D) : Prop :=
  ∀ t (ht : 0 < t) (f g : Operators.physicalSpace D),
    Integrable (kernelPair μ (K ⟨t, ht⟩) f g) (μ.prod μ) ∧
    inner ℂ g (P t f) = ∫ z, kernelPair μ (K ⟨t, ht⟩) f g z ∂(μ.prod μ)

/-- Evolution properties, without a form domain criterion or an energy limit. -/
def HeatEvolutionStatement {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (P : ℝ → H →L[ℂ] H) (M : ℝ) : Prop :=
  P 0 = 1 ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
  (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
  (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
  (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖)

/-- Remaining construction and identification of the bounded-potential evolution.
The conclusion contains no energy criterion and no jet-form identification. -/
def EuclideanWeightedEvolutionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ G : Set (Euclidean ι), IsOpen G → HFKA.euclideanZeroEnergy ι κ G →
    ∀ V : Euclidean ι → ℝ, Measurable V → ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
    ∃ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G),
      KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
        (euclideanKernel ι κ G V) P ∧ HeatEvolutionStatement P M

/-- Remaining first-order bounded-potential calculation, on every carrier vector.
This is an unshifted difference of two scalar matrix elements. -/
def EuclideanFirstVariationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ G : Set (Euclidean ι), IsOpen G →
    ∀ V : Euclidean ι → ℝ, Measurable V → ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
    ∀ P₀ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G),
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G (fun _ => 0)) P₀ → HeatEvolutionStatement P₀ 0 →
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G V) P → HeatEvolutionStatement P M →
    ∀ g : Operators.physicalSpace (euclideanFormDomain ι G),
      Tendsto (fun t : ℝ => t⁻¹ *
        ((inner ℂ g (P₀ t g)).re - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (∫ x, V x * ‖(g : EuclideanL2 ι) x‖^2 ∂euclideanLaw ι))

end SFLean.Full.Contrib.HFKA05

module

public import SFLean.Full.Challenge.V2.NCRIDefinitions

@[expose] public section

/-! Definition-only container specialization of the disclosed scalar foundation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open SFLean.Full.Challenge.V2.NCRI

namespace SFLean.Full.Challenge.V3.Foundation

def unitLength : Paths.Length := ⟨1, by norm_num⟩

def configurationStart {N : ℕ} (X : Operators.Ambient N) : Paths.Start N :=
  fun i => Operators.position X i

def containerKernelMass (N : ℕ) (U : Set Operators.R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Operators.Ambient N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    Paths.euclideanBridge N β (configurationStart X) (fun i => configurationStart Y (σ i))
      (Paths.containerSurvives N unitLength a U)

def containerKernel (N : ℕ) (U : Set Operators.R3) (a t : ℝ)
    (X Y : Operators.Ambient N) : ℂ :=
  if ht : 0 < t then ((containerKernelMass N U a ⟨t, ht⟩ X Y).toReal : ℂ) else 0

section General
variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι]

def kernelPair (μ : Measure X) (k : X → X → ℂ)
    (f g : Lp ℂ 2 μ) (z : X × X) : ℂ := star (g z.1) * k z.1 z.2 * f z.2

def KernelEnergyStatement (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (q : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (K : Paths.Duration → X → X → ℂ) (M : ℝ) : Prop :=
  ∃ P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D,
    (∀ t (ht : 0 < t) (f g : Operators.physicalSpace D),
      Integrable (kernelPair μ (K ⟨t, ht⟩) f g) (μ.prod μ) ∧
      inner ℂ g (P t f) = ∫ z, kernelPair μ (K ⟨t, ht⟩) f g z ∂(μ.prod μ)) ∧
    P 0 = 1 ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
    (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
    (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
    (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖) ∧
    (∀ g : Operators.physicalSpace D,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
      ∃ u ∈ D, Operators.scalar u = (g : Lp ℂ 2 μ)) ∧
    (∀ u ∈ D, ∀ g : Operators.physicalSpace D, Operators.scalar u = (g : Lp ℂ 2 μ) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (q u)))
end General

/-- The literal container clause of H-FK, with zero potential and unit rates. -/
def ContainerFeynmanKacStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (Operators.containerAllowed N U a).Nonempty →
    KernelEnergyStatement (Operators.ambientLaw N) (Operators.containerFormDomain N U a)
      Operators.kinetic (fun t => containerKernel N U a t.val) 0

section Spectral
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def heatOperator (D : Set (Operators.FormJet H ι)) (q : Operators.FormJet H ι → ℝ)
    (b : Operators.FormJet H ι → Operators.FormJet H ι → ℂ) (t : ℝ) : H →L[ℂ] H :=
  ∑' k : ℕ, (Real.exp (-t * (Operators.minmax Operators.scalar D q k).toReal) : ℂ) •
    InnerProductSpace.rankOne ℂ (Operators.scalar (Operators.spectralJets D q b k))
      (Operators.scalar (Operators.spectralJets D q b k))
end Spectral

/-- S01: absolute kernel pairing and identification with the fixed spectral heat operator. -/
def S01Statement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (Operators.containerAllowed N U a).Nonempty → ∀ t : ℝ, 0 < t →
    ∀ f g : Operators.physicalSpace (Operators.containerFormDomain N U a),
      Integrable (fun z => star ((g : Operators.ContainerL2 N) z.1) *
        containerKernel N U a t z.1 z.2 * (f : Operators.ContainerL2 N) z.2)
        ((Operators.ambientLaw N).prod (Operators.ambientLaw N)) ∧
      inner ℂ (g : Operators.ContainerL2 N)
        (heatOperator (Operators.containerFormDomain N U a) Operators.kinetic
          Operators.kineticPair t (f : Operators.ContainerL2 N)) =
      ∫ z, star ((g : Operators.ContainerL2 N) z.1) * containerKernel N U a t z.1 z.2 *
        (f : Operators.ContainerL2 N) z.2
        ∂((Operators.ambientLaw N).prod (Operators.ambientLaw N))

def NCRIGivenFKStatement : Prop :=
  ContainerFeynmanKacStatement → NCRIChallengeStatement

def NCRIGivenS01Statement : Prop := S01Statement → NCRIChallengeStatement

end SFLean.Full.Challenge.V3.Foundation

module

public import SFLean.W.WSFK.Coordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Contrib.WSFK
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

/-- The spectral counterpart of the scalar foundation's energy characterization. -/
def SpectralEnergyFamily {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Hamiltonian H I) (P : ℝ → H →L[ℂ] H) (M : ℝ) : Prop :=
  P 0 = 1 ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
    (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
    (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
    (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖) ∧
    (∀ g : H,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
      g ∈ formDomain K) ∧
    (∀ g ∈ formDomain K,
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (formValue K g)))

/-- Uniqueness from the full energy domain and its quadratic form. -/
def SpectralEnergyUniquenessStatement : Prop :=
  ∀ (H I : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Hamiltonian H I), HeatRegular K → ∀ (P : ℝ → H →L[ℂ] H) (M : ℝ),
    0 ≤ M → SpectralEnergyFamily K P M → ∀ t : ℝ, 0 < t → P t = heat K t

/-- Transport the periodic compact smooth jet closure and its scalar carrier to
the restricted sector law. The field linkage identifies the transported form. -/
def PeriodicFormTransportStatement : Prop :=
  ∀ (N C : ℕ) (L : Length) (B : ColorGeometry (Torus L) N C)
    (D : Fix2.SAND.SectorData (d := 3) B),
    Fix2.SAND.GeometricRealization B (torusCharts L) → ColorBounds B →
    Fix2.SAND.DirichletLinked B (torusCharts L) 3 D →
    ∀ σ (V : Defs.Paths.Configuration N L → ℝ), Measurable V →
    ∀ M : ℝ, (∀ x, |V x| ≤ M) →
    ∀ (K : Hamiltonian (SectorSpace B σ) (D.index σ)), HeatRegular K →
    fieldLinked B D σ V K →
    BHYP.KernelEnergyStatement (BHYP.periodicLaw (Direction N) L)
      (BHYP.periodicFormDomain (Direction N) L (flatAllowed B σ))
      (BHYP.scalarForm (BHYP.periodicLaw (Direction N) L) (flatRates σ) (flatPotential B σ V))
      (BHYP.periodicKernel (Direction N) L (flatRates σ) (flatAllowed B σ) (flatPotential B σ V))
      (|sectorGap B σ| + max 0 M) →
    ∃ P : ℝ → SectorSpace B σ →L[ℂ] SectorSpace B σ,
      SpectralEnergyFamily K P (|sectorGap B σ| + max 0 M) ∧
      ∀ t (ht : 0 < t) (f g : SectorSpace B σ),
        let μ := B.law.restrict (colorAllowed B σ)
        let k := fun X Y => BHYP.periodicKernel (Direction N) L (flatRates σ)
          (flatAllowed B σ) (flatPotential B σ V) ⟨t, ht⟩ (flatten N L X) (flatten N L Y)
        Integrable (BHYP.kernelPair μ k f g) (μ.prod μ) ∧
          inner ℂ g (P t f) = ∫ z, BHYP.kernelPair μ k f g z ∂(μ.prod μ)

/-- Elementary Gaussian domination on the compact periodic quotient. -/
def PeriodicKernelBoundStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ (G : Set (BHYP.Periodic ι L)), IsOpen G →
    ∀ (V : BHYP.Periodic ι L → ℝ), Measurable V →
    (∃ M : ℝ, ∀ x, |V x| ≤ M) → ∀ t : Duration,
      Measurable (fun xy : BHYP.Periodic ι L × BHYP.Periodic ι L =>
        BHYP.periodicKernel ι L κ G V t xy.1 xy.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖BHYP.periodicKernel ι L κ G V t x y‖ ≤ C

end SFLean.Full.Contrib.WSFK

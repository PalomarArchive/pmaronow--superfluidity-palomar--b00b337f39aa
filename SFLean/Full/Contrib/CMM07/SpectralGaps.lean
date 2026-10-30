module

public import SFLean.Full.Contrib.CMM.Dict
public import SFLean.W.F2SAN001.Forms

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.Contrib.CMM07
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Operators

/-- Density of the scalar components of the specified closed smooth core. -/
def NativeCoreDensityStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ σ : Assignment a.q.N (a.nstar + 1),
    physicalSpace (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) = ⊤

/-- Only the periodic representative branch of scalar density remains. -/
def TorusCoreDensityStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ L : SFLean.Full.Defs.Paths.Length,
    a.q.geometry = .torus L → ∀ σ : Assignment a.q.N (a.nstar + 1),
      physicalSpace (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) = ⊤

/-- Compactness concerns the inclusion from the scalar-and-gradient norm. -/
def NativeCoreCompactEmbeddingStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ σ : Assignment a.q.N (a.nstar + 1),
    HasCompactFormEmbedding (closure (sectorSmoothCore a.geometry (pathCharts a) σ))

/-- The form expansion for an already constructed complete weak eigenbasis.
This statement constructs no spectrum and gives no heat estimate. -/
def WeakEigenbasisFormExpansionStatement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : Type) [Fintype ι] (D : Set (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (I : Type) (K : Hamiltonian H I) (u : I → FormJet H ι),
    IsClosedForm D q → FormPairLaws D b q →
    (∀ i, u i ∈ D) → (∀ i, scalar (u i) = K.basis i) →
    (∀ i z, z ∈ D → b z (u i) =
      (K.energy i : ℂ) * inner ℂ (scalar z) (K.basis i)) →
      (∀ f, f ∈ formDomain K ↔ ∃ u ∈ D, scalar u = f) ∧
      ∀ u ∈ D, ∀ v ∈ D, formPair K (scalar u) (scalar v) = b u v

/-- A heat estimate for any orthonormal family of weak sector eigenjets.
This estimate does not construct a basis or a spectral operator. -/
def NativeWeakHeatSummabilityStatement : Prop :=
  ∀ a : CMM.Application, a.Valid → ∀ σ : Assignment a.q.N (a.nstar + 1),
    ∀ (I : Type) (u : I → SectorJet (d := 3) a.geometry σ) (E : I → ℝ),
      (∀ i, u i ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ)) →
      Orthonormal ℂ (fun i => u i none) →
      (∀ i z, z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ) →
        W.F2SAN001.sectorJetPair a.geometry 3 σ z (u i) =
          (E i : ℂ) * inner ℂ (z none) (u i none)) →
      ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * E i))

end SFLean.Full.Contrib.CMM07

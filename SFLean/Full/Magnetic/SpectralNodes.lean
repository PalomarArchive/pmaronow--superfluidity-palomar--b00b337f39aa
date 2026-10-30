module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.Full.Operators.Representation

@[expose] public section

/-! Second split of N19, reusing the operator architect's explicit generic leaves. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N19ClosedSymmetricFormStatement : Prop :=
  ∀ p, Valid p → PermutationInvariant p →
    Operators.IsClosedForm (symFormDomain p) (fun u => (magneticPair p u u).re) ∧
    Operators.FormPairLaws (symFormDomain p) (magneticPair p) (fun u => (magneticPair p u u).re)

def N19CompactEmbeddingStatement : Prop :=
  ∀ p, Valid p → PermutationInvariant p → Operators.HasCompactFormEmbedding (symFormDomain p)

def N19InfiniteDimensionStatement : Prop :=
  ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p →
    Operators.InfiniteFormDimensionStatement (symFormDomain p)

def N19CompactResolutionStatement : Prop :=
  ∀ p, Operators.CompactResolutionStatement (H := Hilbert p)

def N19BasisEnumerationStatement : Prop :=
  ∀ p, Operators.CompactBasisEnumerationStatement (H := Hilbert p) (ι := Paths.Direction p.N)

def N19PositiveResolventStatement : Prop :=
  ∀ p, Operators.PositiveShiftedResolventStatement (H := Hilbert p) (ι := Paths.Direction p.N)

def N19ResolventEigenfamilyStatement : Prop :=
  ∀ p, Operators.ResolventToFormEigenfamilyStatement (H := Hilbert p) (ι := Paths.Direction p.N)

def N19MinmaxCharacterizationStatement : Prop :=
  ∀ p, Operators.MinmaxCharacterizationStatement (H := Hilbert p) (ι := Paths.Direction p.N)

def N19TraceExpansionStatement : Prop :=
  ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p → ∀ β,
    (∃ u, Operators.IsMinmaxEigenfamily (symFormDomain p)
      (fun v => (magneticPair p v v).re) (magneticPair p) u) →
    boseTransition p β = Operators.heatOperator (symFormDomain p)
      (fun u => (magneticPair p u u).re) (magneticPair p) β.val →
    positiveTrace (boseTransition p β) = symHeatSum p β.val

def N19TraceFiniteStatement : Prop :=
  N18KernelL2Statement → N18HilbertSchmidtStatement → N18TraceFactorizationStatement →
  ∀ p, Valid p → PermutationInvariant p → ∀ β,
    (∀ t, symKernelSpec p t (boseTransition p t)) → positiveTrace (boseTransition p β) ≠ ⊤

def N19HeatPositiveStatement : Prop :=
  N19EigenfamilyStatement → ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p →
    ∀ t : ℝ, 0 < t → symHeatSum p t ≠ 0

def N18SymmetricFamilyStatement : Prop :=
  ∀ p, Valid p → PermutationInvariant p → ∀ t, symKernelSpec p t (boseTransition p t)

def N19BoseEigenActionStatement : Prop :=
  MagneticFKStatement → N19EigenfamilyStatement → ∀ p, Valid p → p.domain.Nonempty →
  PermutationInvariant p → ∀ β, symKernelSpec p β (boseTransition p β) → ∀ k,
    let u := Operators.spectralJets (symFormDomain p) (fun v => (magneticPair p v v).re) (magneticPair p)
    boseTransition p β (Operators.scalar (u k)) =
      (Real.exp (-β.val * (Operators.minmax Operators.scalar (symFormDomain p)
        (fun v => (magneticPair p v v).re) k).toReal) : ℂ) • Operators.scalar (u k)

def N19BoseRangeStatement : Prop :=
  ∀ p, Valid p → PermutationInvariant p → ∀ β,
    symKernelSpec p β (boseTransition p β) → ∀ f,
      boseTransition p β f ∈ Operators.physicalSpace (symFormDomain p)

def N19HeatSummabilityStatement : Prop :=
  N19BoseEigenActionStatement → N18SymmetricFamilyStatement → N18KernelL2Statement →
  N18HilbertSchmidtStatement → N18TraceFactorizationStatement → MagneticFKStatement →
  N19EigenfamilyStatement → ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p →
    ∀ β : Duration, symHeatSum p β.val ≠ ⊤

def N19SpectralFromActionStatement : Prop :=
  N19BoseEigenActionStatement → N19BoseRangeStatement → N19HeatSummabilityStatement →
  N18SymmetricFamilyStatement → N18KernelL2Statement → N18HilbertSchmidtStatement →
  N18TraceFactorizationStatement → N19SpectralOperatorStatement

theorem assemble_eigenfamily (hclosed : N19ClosedSymmetricFormStatement)
    (hcompact : N19CompactEmbeddingStatement) (hinfinite : N19InfiniteDimensionStatement)
    (hresolution : N19CompactResolutionStatement) (henum : N19BasisEnumerationStatement)
    (hpositive : N19PositiveResolventStatement) (heigen : N19ResolventEigenfamilyStatement)
    (hminmax : N19MinmaxCharacterizationStatement) : N19EigenfamilyStatement := by
  intro p hp hne hpi
  exact Operators.minmaxSpectrum (hresolution p) (henum p) (hpositive p) (heigen p) (hminmax p)
    (symFormDomain p) (fun u => (magneticPair p u u).re) (magneticPair p)
    (hclosed p hp hpi).1 (hclosed p hp hpi).2 (hcompact p hp hpi) (hinfinite p hp hne hpi)

theorem assemble_symmetricFamily (hop : N18SymmetricOperatorStatement)
    (hdis : N16DisintegrationStatement) (hperm : N11PermutationStatement)
    (h8 : N8ConstructionStatement) (hlaw : R02NamedLawsStatement)
    (hkill : R05ContinuousKillingStatement) (hcell : R01CellStatement) : N18SymmetricFamilyStatement :=
  hop hdis hperm h8 hlaw hkill hcell

theorem assemble_spectralTrace (hexpand : N19TraceExpansionStatement)
    (hpos : N19HeatPositiveStatement) (hfinite : N19TraceFiniteStatement)
    (hl2 : N18KernelL2Statement) (hhs : N18HilbertSchmidtStatement)
    (hfactor : N18TraceFactorizationStatement) (hfamily : N18SymmetricFamilyStatement) :
    N19SpectralTraceStatement := by
  intro heigen hop hfk p hp hne hpi β hspec
  have he := hexpand p hp hne hpi β (heigen p hp hne hpi) (hop hfk heigen p hp hne hpi β hspec)
  have hf := hfinite hl2 hhs hfactor p hp hpi β (hfamily p hp hpi)
  refine ⟨hpos heigen p hp hne hpi β.val β.property, ?_, he⟩
  rwa [he] at hf

end SFLean.Full.Magnetic

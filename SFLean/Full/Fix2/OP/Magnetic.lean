module

public import SFLean.Full.Fix2.OP.Representation
public import SFLean.Full.Magnetic.SpectralNodes

@[expose] public section

/-! The compact-spectrum caller uses the corrected complete-space tasks. -/
noncomputable section
set_option autoImplicit false
open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Magnetic

namespace SFLean.Full.Fix2.OP

def N19BasisEnumerationStatementV2 : Prop :=
  ∀ p, CompactBasisEnumerationStatementV2 (H := Hilbert p) (ι := Paths.Direction p.N)

def N19PositiveResolventStatementV2 : Prop :=
  ∀ p, PositiveShiftedResolventStatementV2 (H := Hilbert p) (ι := Paths.Direction p.N)

theorem n19BasisEnumerationV2 : N19BasisEnumerationStatementV2 :=
  fun _ => compactBasisEnumerationV2

theorem n19PositiveResolventV2 : N19PositiveResolventStatementV2 :=
  fun _ => positiveShiftedResolventV2

theorem magneticEigenfamilyFromV2 (hclosed : N19ClosedSymmetricFormStatement)
    (hcompact : N19CompactEmbeddingStatement) (hinfinite : N19InfiniteDimensionStatement)
    (hresolution : N19CompactResolutionStatement) (henum : N19BasisEnumerationStatementV2)
    (hpositive : N19PositiveResolventStatementV2) (heigen : N19ResolventEigenfamilyStatement)
    (hminmax : N19MinmaxCharacterizationStatement) : N19EigenfamilyStatement := by
  intro p hp hne hpi
  exact minmaxSpectrumFromV2 (hresolution p) (henum p) (hpositive p) (heigen p) (hminmax p)
    (symFormDomain p) (fun u => (magneticPair p u u).re) (magneticPair p)
    (hclosed p hp hpi).1 (hclosed p hp hpi).2 (hcompact p hp hpi) (hinfinite p hp hne hpi)

end SFLean.Full.Fix2.OP

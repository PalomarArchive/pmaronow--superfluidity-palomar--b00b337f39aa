module

public import SFLean.Full.Entropy.Fix.MatrixRelativeSpectrum

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators ENNReal ComplexOrder MatrixOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Concrete finite spectral formula, with the complete finite eigenbases supplied by Mathlib. -/
def finiteRelativeValue {d : Type*} [Fintype d] [DecidableEq d]
    {M N : Matrix d d ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) : ℝ≥0∞ :=
  ∑ i, ∑ j, ENNReal.ofReal
    (Regularization.matrixOverlap hM.eigenvectorUnitary hN.eigenvectorUnitary i j) *
    scalarRelative (hM.eigenvalues i) (hN.eigenvalues j)

/-- The regularized relative entropy of finite states equals its finite spectral formula. -/
def MatrixRelativeSpectralStatementV2 (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  ∀ (M N : Matrix d d ℂ) (hM : M.PosSemidef) (hN : N.PosSemidef),
    M.trace.re = 1 → N.trace.re = 1 →
      matrixRelative M N = finiteRelativeValue hM.isHermitian hN.isHermitian

theorem matrix_relative_spectral_v2 (d : Type*) [Fintype d] [DecidableEq d] :
    MatrixRelativeSpectralStatementV2 d := by
  intro M N hM hN htM htN
  exact Regularization.matrixRelative_spectral hM hN htM htN

/-- Remaining infinite-space identification, separated from the finite regularization limit. -/
def FlaggedSpectralIdentificationStatementV2 (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r s : RelativePair E) (n : ℕ), r.Valid a → s.Valid a →
    s.first = flagOperator a r.first n → s.second = flagOperator a r.second n →
    ∀ (hM : (flagMatrix a r.first n).IsHermitian)
      (hN : (flagMatrix a r.second n).IsHermitian),
        s.value = finiteRelativeValue hM hN

/-- Same concrete target as the original identification, reached through the smaller nodes. -/
def FlaggedRelativeIdentificationStatementV2 (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r s : RelativePair E) (n : ℕ), r.Valid a → s.Valid a →
    s.first = flagOperator a r.first n → s.second = flagOperator a r.second n →
    s.value = matrixRelative (flagMatrix a r.first n) (flagMatrix a r.second n)

omit [CompleteSpace E] in
theorem flagged_relative_identification_v2 (a : HilbertBasis ℕ ℂ E)
    (hflag : FlaggedMatrixStateStatement a)
    (hfinite : ∀ n, MatrixRelativeSpectralStatementV2 (Fin n ⊕ Unit))
    (hspectral : FlaggedSpectralIdentificationStatementV2 a) :
    FlaggedRelativeIdentificationStatementV2 a := by
  intro r s n hr hs he1 he2
  obtain ⟨hM,htM⟩ := hflag r.first hr.1 n
  obtain ⟨hN,htN⟩ := hflag r.second hr.2.1 n
  exact (hspectral r s n hr hs he1 he2 hM.isHermitian hN.isHermitian).trans
    (hfinite n _ _ hM hN htM htN).symm

end
end SFLean.Full.Entropy.Fix

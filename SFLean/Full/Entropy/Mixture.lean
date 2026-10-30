module

public import SFLean.Full.Entropy.Relative
public import SFLean.Full.Entropy.Vendor.MatrixDPI

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators ENNReal Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Regularization stays trace one on the density matrices where it is used. -/
def regularizedMatrix {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (n : ℕ) : Matrix d d ℂ :=
  (1 + (Fintype.card d : ℝ) / (n+1))⁻¹ • (M + (1 / (n+1) : ℝ) • 1)

def regularizedRelative {d : Type*} [Fintype d] [DecidableEq d]
    (M N : Matrix d d ℂ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((regularizedMatrix M n *
    (CFC.log (regularizedMatrix M n) - CFC.log (regularizedMatrix N n))).trace.re)

/-- Finite Umegaki entropy defined at singular matrices by positive regularization. -/
def matrixRelative {d : Type*} [Fintype d] [DecidableEq d]
    (M N : Matrix d d ℂ) : ℝ≥0∞ := liminf (regularizedRelative M N) atTop

def matrixMixture {d : Type*} [Fintype d] {k : ℕ} (p : Fin k → ℝ)
    (T : Fin k → Matrix d d ℂ) : Matrix d d ℂ := ∑ i, p i • T i

def CompatibleWeights {k : ℕ} (p q : Fin k → ℝ) : Prop :=
  ProbabilityWeights p ∧ ProbabilityWeights q ∧ ∀ i, 0 < p i → 0 < q i

/-- Remaining finite label-erasure step after the donor's full-rank trace-dual theorem. -/
def RegularizedMixtureStatement (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  ∀ (k : ℕ) (T : Fin k → Matrix d d ℂ),
    (∀ i, (T i).PosSemidef ∧ (T i).trace.re = 1) →
    ∀ p q : Fin k → ℝ, CompatibleWeights p q → ∀ n,
      regularizedRelative (matrixMixture p T) (matrixMixture q T) n ≤ classicalRelative p q

/-- Singular finite common-mixture DPI. -/
def FiniteMixtureStatement (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  ∀ (k : ℕ) (T : Fin k → Matrix d d ℂ),
    (∀ i, (T i).PosSemidef ∧ (T i).trace.re = 1) →
    ∀ p q : Fin k → ℝ, CompatibleWeights p q →
      matrixRelative (matrixMixture p T) (matrixMixture q T) ≤ classicalRelative p q

/-- The last coordinate records the mass discarded by the spatial compression. -/
def flagMatrix (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  fun i j => match i,j with
  | .inl i, .inl j => inner ℂ (a i.val) (T (a j.val))
  | .inr _, .inr _ => ((1 - ∑ i : Fin n, diagonal a T i.val : ℝ) : ℂ)
  | _, _ => 0

/-- Flagged compression is a positive trace-preserving map on the actual states. -/
def FlaggedMatrixStateStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ T : E →L[ℂ] E, Density a T → ∀ n,
    (flagMatrix a T n).PosSemidef ∧ (flagMatrix a T n).trace.re = 1

/-- The same compression preserves the common-ensemble structure exactly. -/
def FlaggedMixtureAffineStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℝ) (T : Fin k → E →L[ℂ] E), ProbabilityWeights p → ∀ n,
    flagMatrix a (mixture p T) n = matrixMixture p (fun i => flagMatrix a (T i) n)

/-- The flagged matrix embedded using the first n+1 vectors of the supplied basis. -/
def flagOperator (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (n : ℕ) : E →L[ℂ] E :=
  (∑ i : Fin n, ∑ j : Fin n, (inner ℂ (a i.val) (T (a j.val))) •
    InnerProductSpace.rankOne ℂ (a i.val) (a j.val)) +
    (1 - ∑ i : Fin n, diagonal a T i.val) • InnerProductSpace.rankOne ℂ (a n) (a n)

/-- Trace-distance convergence of the explicit trace-preserving flagged compression. -/
def FlaggedTraceDistanceStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ T : E →L[ℂ] E, Density a T →
    Tendsto (fun n => traceDistance a (flagOperator a T n) T) atTop (𝓝 0)

/-- Positive finite-rank flags possess complete countable spectral decompositions. -/
def FlaggedSpectralLiftStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → ∀ n, ∃ s : RelativePair E,
    s.Valid a ∧ s.first = flagOperator a r.first n ∧ s.second = flagOperator a r.second n

/-- Finite regularization agrees with the spectral formula for these actual finite flags. -/
def FlaggedRelativeIdentificationStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r s : RelativePair E) (n : ℕ), r.Valid a → s.Valid a →
    s.first = flagOperator a r.first n → s.second = flagOperator a r.second n →
    s.value = matrixRelative (flagMatrix a r.first n) (flagMatrix a r.second n)

/-- Finite flags lifted to the original Hilbert space, with complete spectral data. -/
def FlaggedLiftStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → ∃ s : ℕ → RelativePair E,
    (∀ n, (s n).Valid a) ∧ RelativePair.Converges a s r ∧
    ∀ n, (s n).value = matrixRelative (flagMatrix a r.first n) (flagMatrix a r.second n)

/-- A narrow consequence of the joint lower-semicontinuity theorem. -/
def FlaggedRelativeApproximationStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ r : RelativePair E, r.Valid a → r.value ≤
    liminf (fun n => matrixRelative (flagMatrix a r.first n) (flagMatrix a r.second n)) atTop

/-- [BEC] spatial:116–132: erase a finite classical register on separable output. -/
def CommonMixtureStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (k : ℕ) (T : Fin k → E →L[ℂ] E), (∀ i, Density a (T i)) →
    ∀ p q : Fin k → ℝ, CompatibleWeights p q →
    ∀ r : RelativePair E, r.Valid a → r.first = mixture p T → r.second = mixture q T →
      r.value ≤ classicalRelative p q

/-- Finite-mixture bounds survive the positive-simple approximation used in the tilt. -/
def CommonMixtureLimitStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r : ℕ → RelativePair E) (s : RelativePair E) (c : ℕ → ℝ≥0∞) (L : ℝ≥0∞),
    (∀ n, (r n).Valid a) → s.Valid a → RelativePair.Converges a r s →
    (∀ n, (r n).value ≤ c n) → Tendsto c atTop (𝓝 L) → s.value ≤ L

omit [CompleteSpace E] in
theorem flagged_mixture_affine (a : HilbertBasis ℕ ℂ E) : FlaggedMixtureAffineStatement a := by
  intro k p T hp n
  have hinner (i j : ℕ) : inner ℂ (a i) (mixture p T (a j)) =
      ∑ l, (p l : ℂ) * inner ℂ (a i) (T l (a j)) := by
    simp only [mixture, sum_apply, smul_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    rfl
  have hdiag (j : ℕ) : diagonal a (mixture p T) j = ∑ i, p i * diagonal a (T i) j := by
    simpa [diagonal] using congrArg Complex.re (hinner j j)
  have hreal : 1 - ∑ j : Fin n, diagonal a (mixture p T) j.val =
      ∑ i, p i * (1 - ∑ j : Fin n, diagonal a (T i) j.val) := by
    simp_rw [hdiag, mul_sub, mul_one, Finset.mul_sum]
    rw [Finset.sum_sub_distrib, hp.2, Finset.sum_comm]
  ext i j
  simp only [matrixMixture, Matrix.sum_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul]
  rcases i with i | i <;> rcases j with j | j
  · change inner ℂ (a i.val) (mixture p T (a j.val)) =
      ∑ l : Fin k, (p l : ℂ) * inner ℂ (a i.val) (T l (a j.val))
    exact hinner i.val j.val
  · simp only [flagMatrix, mul_zero, Finset.sum_const_zero]
  · simp only [flagMatrix, mul_zero, Finset.sum_const_zero]
  · change ((1 - ∑ i : Fin n, diagonal a (mixture p T) i.val : ℝ) : ℂ) =
      ∑ l : Fin k, (p l : ℂ) * ((1 - ∑ i : Fin n, diagonal a (T l) i.val : ℝ) : ℂ)
    exact_mod_cast hreal

theorem finite_mixture (d : Type*) [Fintype d] [DecidableEq d]
    (h : RegularizedMixtureStatement d) : FiniteMixtureStatement d := by
  intro k T hT p q hpq
  exact liminf_le_of_frequently_le' ((Filter.Eventually.of_forall (h k T hT p q hpq)).frequently)

theorem flagged_lift (a : HilbertBasis ℕ ℂ E)
    (hdistance : FlaggedTraceDistanceStatement a) (hspectral : FlaggedSpectralLiftStatement a)
    (hidentify : FlaggedRelativeIdentificationStatement a) : FlaggedLiftStatement a := by
  intro r hr
  choose s hs he1 he2 using hspectral r hr
  refine ⟨s,hs,⟨?_,?_⟩,fun n => hidentify r (s n) n hr (hs n) (he1 n) (he2 n)⟩
  · simpa only [he1] using hdistance r.first hr.1
  · simpa only [he2] using hdistance r.second hr.2.1

theorem flagged_relative_approximation (a : HilbertBasis ℕ ℂ E)
    (hlift : FlaggedLiftStatement a) (hlsc : RelativeEntropyLowerSemicontinuityStatement a) :
    FlaggedRelativeApproximationStatement a := by
  intro r hr
  obtain ⟨s, hs, hc, heq⟩ := hlift r hr
  have h := hlsc s r hs hr hc
  simpa only [heq] using h

omit [CompleteSpace E] in
theorem common_mixture (a : HilbertBasis ℕ ℂ E)
    (hfinite : ∀ n, FiniteMixtureStatement (Fin n ⊕ Unit))
    (hflag : FlaggedMatrixStateStatement a) (haffine : FlaggedMixtureAffineStatement a)
    (happrox : FlaggedRelativeApproximationStatement a) : CommonMixtureStatement a := by
  intro k T hT p q hpq r hr he1 he2
  apply (happrox r hr).trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro n
  rw [he1, he2, haffine k p T hpq.1 n, haffine k q T hpq.2.1 n]
  exact hfinite n k (fun i => flagMatrix a (T i) n) (fun i => hflag (T i) (hT i) n) p q hpq

theorem common_mixture_limit (a : HilbertBasis ℕ ℂ E)
    (hlsc : RelativeEntropyLowerSemicontinuityStatement a) : CommonMixtureLimitStatement a := by
  intro r s c L hr hs hc hb hL
  apply (hlsc r s hr hs hc).trans
  rw [← hL.liminf_eq]
  exact liminf_le_liminf (Filter.Eventually.of_forall hb)

end
end SFLean.Full.Entropy

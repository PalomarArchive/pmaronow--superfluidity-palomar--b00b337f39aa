module

public import SFLean.Full.Entropy.Definitions
public import SFLean.Full.Entropy.Vendor.GibbsVariational
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology ComplexOrder MatrixOrder
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

/-- Ordered positive eigenvalues; zero vectors represent the unused tail at finite rank. -/
def SpectralResolution (T : E →L[ℂ] E) (v : ℕ → E) (p : ℕ → ℝ) : Prop :=
  Antitone p ∧ (∀ i, 0 ≤ p i) ∧
    (∀ i, ‖v i‖ = if p i = 0 then 0 else 1) ∧
    (∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) ∧
    ∀ x, HasSum (fun i => ((p i : ℂ) * inner ℂ (v i) x) • v i) (T x)

/-- Compact spectral decomposition, ordered only on the positive spectral subspace. -/
def PositiveSpectralResolutionStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ T : E →L[ℂ] E, Density a T → ∃ v p, SpectralResolution T v p

/-- Trace and finite entropy are recovered from the ordered positive eigenvalues. -/
def SpectralEntropyTraceStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ T : E →L[ℂ] E, Density a T → FiniteEntropy a T →
  ∀ v p, SpectralResolution T v p →
    HasSum p 1 ∧ HasSum (fun i => Real.negMulLog (p i)) (entropy a T)

/-- A sorted finite spectrum, extended by zeros, with its actual entropy sum. -/
def MatrixSpectrum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (p : ℕ → ℝ) : Prop :=
  ∃ (hM : M.IsHermitian) (e : Fin (Fintype.card n) ≃ n),
    Antitone p ∧ (∀ i, p i ∈ Set.Icc 0 1) ∧
    (∀ i, p i = if h : i < Fintype.card n then hM.eigenvalues (e ⟨i,h⟩) else 0) ∧
    HasSum (fun i => Real.negMulLog (p i)) (matrixEntropy M)

/-- Finite PSD matrices of trace at most one have such sorted spectra. -/
def FiniteMatrixSpectrumStatement (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ M : Matrix n n ℂ, M.PosSemidef → M.trace.re ≤ 1 → ∃ p, MatrixSpectrum M p

/-- Scalar domination needed for the entropy tail, including normalization constants. -/
def ScalarEntropyEnvelopeStatement : Prop :=
  ∀ C x y : ℝ, 1 ≤ C → x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → y ≤ C * x →
    Real.negMulLog y ≤ C * (x + Real.negMulLog x)

/-- Dominated entropy convergence, stated with all summability and tail bounds. -/
def DominatedEntropyLimitStatement : Prop :=
  ∀ (p : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (C : ℝ), 1 ≤ C →
    (∀ i, p i ∈ Set.Icc 0 1) → Summable p → Summable (fun i => Real.negMulLog (p i)) →
    (∀ n i, q n i ∈ Set.Icc 0 1) →
    (∀ᶠ n in atTop, ∀ i, q n i ≤ C * p i) →
    (∀ i, Tendsto (fun n => q n i) atTop (𝓝 (p i))) →
    Tendsto (fun n => ∑' i, Real.negMulLog (q n i)) atTop
      (𝓝 (∑' i, Real.negMulLog (p i)))

theorem scalar_entropy_envelope : ScalarEntropyEnvelopeStatement := by
  intro C x y hC hx hy hxy
  by_cases hz : x = 0
  · have hyz : y = 0 := by rw [hz, mul_zero] at hxy; exact le_antisymm hxy hy.1
    simp [hz, hyz]
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hz)
  have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2)
  have h := Vendor.QuantumTrace.negMulLog_le_crossEntropy hy.1 hxp
  have hm := mul_le_mul_of_nonneg_right hxy hlog
  have hc : x ≤ C * x := le_mul_of_one_le_left hx.1 hC
  change -y * Real.log y ≤ C * (x + (-x * Real.log x))
  dsimp only [Real.negMulLog] at h
  nlinarith [hy.1]

theorem dominated_entropy_limit : DominatedEntropyLimitStatement := by
  intro p q C hC hp hpsum hpent hq hdom hlim
  apply tendsto_tsum_of_dominated_convergence (bound := fun i => C * (p i + Real.negMulLog (p i)))
  · exact (hpsum.add hpent).mul_left C
  · intro i
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp (hlim i)
  · filter_upwards [hdom] with n hn i
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hq n i).1 (hq n i).2)]
    exact scalar_entropy_envelope C (p i) (q n i) hC (hp i) (hq n i) (hn i)

end
end SFLean.Full.Entropy

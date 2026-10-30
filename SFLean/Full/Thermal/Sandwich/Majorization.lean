module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Scalar majorization is kept separate from the continuum form argument. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal Topology
namespace SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def PositiveCompactBasisStatement (_a : HilbertBasis I ℂ H) : Prop :=
  ∀ T : H →L[ℂ] H, T.IsPositive → IsCompactOperator T → Function.Injective T →
    ∃ (b : HilbertBasis I ℂ H) (x : I → ℝ), PositiveSpectrum T b x

def BasisPowerTraceStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (T : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (x : I → ℝ),
    T.IsPositive → PositiveSpectrum T b x → ∀ q : ℝ, 0 < q →
      Summable (fun i => (x i) ^ q) →
        FinitePowerTrace a T q ∧ powerTrace a T q = ∑' i, (x i) ^ q

def FiniteLogBound (S : SandwichData H I) (x : I → ℝ) : Prop :=
  ∀ s : Finset I, (∑ i ∈ s, Real.log (x i)) ≤
    -S.time * lowestEnergySum S.tilted s.card

def SpectrumSelectionStatement (S : SandwichData H I) : Prop :=
  FiniteEigenframeVolumeStatement S →
    ∀ (b : HilbertBasis I ℂ H) (x : I → ℝ), PositiveSpectrum (sandwich S) b x →
      FiniteLogBound S x

def EnergySumAttainmentStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ k : ℕ, Nonempty (Fin k ↪ I) →
    ∃ j : Fin k ↪ I, (∑ i, K.energy (j i)) = lowestEnergySum K k

def HingeVariationalStatement (I : Type*) : Prop :=
  ∀ (u : I → ℝ) (h : ℝ),
    hingeSum u h = ⨆ s : Finset I, ENNReal.ofReal (∑ i ∈ s, (u i - h))

def FiniteHingeComparisonStatement (S : SandwichData H I) : Prop :=
  EnergySumAttainmentStatement S.tilted → HingeVariationalStatement I →
    ValidSandwich S → ∀ x : I → ℝ, (∀ i, 0 < x i) → FiniteLogBound S x →
      ∀ h : ℝ, hingeSum (fun i => Real.log (x i)) h ≤
        hingeSum (fun i => -S.time * S.tilted.energy i) h

def HingeExponentialIntegralStatement : Prop :=
  ∀ q u : ℝ, 0 < q →
    (∫⁻ h, ENNReal.ofReal (q ^ 2 * Real.exp (q * h) * hinge u h) ∂realLaw) =
      ENNReal.ofReal (Real.exp (q * u))

def HingeTonelliStatement (I : Type*) [Countable I] : Prop :=
  HingeExponentialIntegralStatement → ∀ (u : I → ℝ) (q : ℝ), 0 < q →
    (∑' i, ENNReal.ofReal (Real.exp (q * u i))) =
      ∫⁻ h, ENNReal.ofReal (q ^ 2 * Real.exp (q * h)) * hingeSum u h ∂realLaw

def NonnegativeSeriesComparisonStatement (I : Type*) : Prop :=
  ∀ u v : I → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → Summable v →
    (∑' i, ENNReal.ofReal (u i)) ≤ ∑' i, ENNReal.ofReal (v i) →
      Summable u ∧ (∑' i, u i) ≤ ∑' i, v i

def ScalarSandwichPowersStatement (S : SandwichData H I) : Prop :=
  ValidSandwich S → ∀ x : I → ℝ, (∀ i, 0 < x i) → FiniteLogBound S x →
    ∀ q : ℝ, 0 < q → Summable (fun i => (x i) ^ q) ∧
      (∑' i, (x i) ^ q) ≤ heatTrace S.tilted (q * S.time)

theorem nonnegativeSeriesComparison : NonnegativeSeriesComparisonStatement I := by
  intro u v hu hv hsv hle
  have ht : (∑' i, ENNReal.ofReal (u i)) ≠ ∞ :=
    ne_top_of_le_ne_top hsv.tsum_ofReal_ne_top hle
  have hsu : Summable u := by
    simpa only [ENNReal.toReal_ofReal (hu _)] using ENNReal.summable_toReal ht
  refine ⟨hsu, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hu hsu,
    ← ENNReal.ofReal_tsum_of_nonneg hv hsv] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hv)).mp hle

theorem hingeLaplaceComparison [Countable I]
    (hintegral : HingeExponentialIntegralStatement) (htonelli : HingeTonelliStatement I)
    (u v : I → ℝ) (h : ∀ r : ℝ, hingeSum u r ≤ hingeSum v r)
    (q : ℝ) (hq : 0 < q) :
    (∑' i, ENNReal.ofReal (Real.exp (q * u i))) ≤
      ∑' i, ENNReal.ofReal (Real.exp (q * v i)) := by
  rw [htonelli hintegral u q hq, htonelli hintegral v q hq]
  exact lintegral_mono (fun r => mul_le_mul_right (h r) _)

theorem scalarSandwichPowers [Countable I] (S : SandwichData H I)
    (hattain : EnergySumAttainmentStatement S.tilted)
    (hvariational : HingeVariationalStatement I)
    (hhinge : FiniteHingeComparisonStatement S)
    (hintegral : HingeExponentialIntegralStatement) (htonelli : HingeTonelliStatement I) :
    ScalarSandwichPowersStatement S := by
  intro hS x hx hlog q hq
  have hh := hhinge hattain hvariational hS x hx hlog
  have he := hingeLaplaceComparison hintegral htonelli
    (fun i => Real.log (x i)) (fun i => -S.time * S.tilted.energy i) hh q hq
  have hp : ∀ i, Real.exp (q * Real.log (x i)) = (x i) ^ q := by
    intro i
    rw [Real.rpow_def_of_pos (hx i)]
    congr 1
    ring
  have ht : ∀ i, q * (-S.time * S.tilted.energy i) = -(q * S.time) * S.tilted.energy i :=
    fun i => by ring
  simp_rw [hp, ht] at he
  exact nonnegativeSeriesComparison _ _ (fun i => Real.rpow_nonneg (hx i).le q)
    (fun i => (Real.exp_pos _).le) (hS.2.2.1.2 (q * S.time) (mul_pos hq hS.1)) he

end SFLean.Full.Thermal.Sandwich

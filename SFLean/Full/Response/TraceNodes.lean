module

public import SFLean.Full.Response.BlockOperatorNodes
public import SFLean.Full.Operators.HeatIdentification
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Heat interfaces are reused from OP; matrix and series steps are separate nodes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

def FiniteSimultaneousDiagonalizationStatement : Prop :=
  ∀ d (P : Fin 3 → Matrix (Fin d) (Fin d) ℂ),
    (∀ b, (P b).IsHermitian) → (∀ b c, Commute (P b) (P c)) →
    ∃ Q : Matrix (Fin d) (Fin d) ℂ, ∃ p : Fin 3 → Fin d → ℝ,
      Q.conjTranspose * Q = 1 ∧ Q * Q.conjTranspose = 1 ∧
      ∀ b, Q.conjTranspose * P b * Q = Matrix.diagonal (fun i => (p b i : ℂ))

def BlockHeatTraceStatement : Prop :=
  TorusMinmaxSpectrumStatement → TorusHeatTraceStatement →
  (∀ N L, HeatTraceBasisStatement (H := TorusL2 N L) (ι := Direction N)) →
  FiniteSimultaneousDiagonalizationStatement →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B → BlockOperatorCore B →
      ∀ ϑ, Summable (blockTraceTerm B (inverseTemperature T) ϑ) ∧
        ((torusPartition N L a T ϑ).toReal : ℂ) = blockPartition B (inverseTemperature T) ϑ

def GroupedWeightedHeatStatement : Prop :=
  TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → ∀ m : ℕ, ∀ t : ℝ, 0 < t →
      Summable (fun k => (B.size k : ℝ) * (1 + B.energy k) ^ m * Real.exp (-t * B.energy k))

def BlockDerivativeBound {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) : Prop :=
  (∀ k, ContDiff ℝ 2 (fun ϑ => blockTraceTerm B β ϑ k)) ∧
  ∀ k (j : ℕ), j ≤ 2 → ∀ r : ℝ, 0 < r → ∀ ϑ ∈ Metric.closedBall (0 : R3) r,
    ‖iteratedFDeriv ℝ j (fun x => blockTraceTerm B β x k) ϑ‖ ≤
      Real.exp (-β.val * B.energy k) * (B.size k : ℝ) *
        (2 * β.val * Real.sqrt (N * B.energy k) / L.val) ^ j *
          Real.exp (β.val * B.energy k / 2 + 2 * β.val * N * r ^ 2 / L.val ^ 2)

def FiniteExponentialDerivativeStatement : Prop :=
  FiniteSimultaneousDiagonalizationStatement →
  ∀ N L a (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B →
    MomentumEnergyBound B → ∀ β, BlockDerivativeBound B β

def C2Majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → E → ℂ) : Prop :=
  (∀ k, ContDiff ℝ 2 (g k)) ∧ ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
    ∀ (j : ℕ), j ≤ 2 → ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k,
      ‖iteratedFDeriv ℝ j (g k) x‖ ≤ M k

def HeatDerivativeMajorantStatement : Prop :=
  GroupedWeightedHeatStatement → TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → ∀ β, BlockDerivativeBound B β →
      C2Majorant (fun k ϑ => blockTraceTerm B β ϑ k)

def C2SeriesConclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → E → ℂ) : Prop :=
  (∀ (j : ℕ), j ≤ 2 → ∀ x, Summable (fun k => iteratedFDeriv ℝ j (g k) x)) ∧
  (∀ (j : ℕ), j ≤ 2 → ∀ r : ℝ, 0 < r →
    TendstoUniformlyOn
      (fun n x => ∑ k ∈ Finset.range n, iteratedFDeriv ℝ j (g k) x)
      (fun x => ∑' k, iteratedFDeriv ℝ j (g k) x) atTop (Metric.closedBall (0 : E) r)) ∧
  ContDiff ℝ 2 (fun x => ∑' k, g k x)

def DominatedC2SeriesStatement : Prop :=
  ∀ g : ℕ → R3 → ℂ, C2Majorant g → C2SeriesConclusion g

def TracePackageStatement : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B →
      MomentumEnergyBound B → BlockOperatorCore B →
      (∀ ϑ, torusPartition N L a T ϑ ≠ 0 ∧ torusPartition N L a T ϑ ≠ ⊤ ∧
        ((torusPartition N L a T ϑ).toReal : ℂ) = blockPartition B (inverseTemperature T) ϑ) ∧
      BlockSeriesC2 B (inverseTemperature T) ∧
      ContDiff ℝ 2 (torusFreeEnergyVector N L a T)

theorem gaussianPrefactorC2 (N : ℕ) (L : Length) (β : Paths.Duration) :
    ContDiff ℝ 2 (fun ϑ : R3 =>
      (Real.exp (-β.val * N * ‖ϑ‖ ^ 2 / L.val ^ 2) : ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  exact ((contDiff_const.mul (contDiff_norm_sq ℝ :
    ContDiff ℝ 2 (fun ϑ : R3 => ‖ϑ‖ ^ 2))).div_const (L.val ^ 2)).exp

theorem vectorFreeEnergyC2 (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (hZ : ∀ ϑ, torusPartition N L a T ϑ ≠ 0 ∧ torusPartition N L a T ϑ ≠ ⊤)
    (hc : ContDiff ℝ 2 (fun ϑ => (torusPartition N L a T ϑ).toReal)) :
    ContDiff ℝ 2 (torusFreeEnergyVector N L a T) := by
  have heq : torusFreeEnergyVector N L a T =
      (fun ϑ => -T.val * Real.log (torusPartition N L a T ϑ).toReal) := by
    funext ϑ
    simp only [torusFreeEnergyVector, freeEnergy, ite_eq_left (hZ ϑ)]
  rw [heq]
  exact contDiff_const.mul (hc.log (fun ϑ =>
    (ENNReal.toReal_pos (hZ ϑ).1 (hZ ϑ).2).ne'))

theorem tracePackage (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (htrace : ∀ N L, HeatTraceBasisStatement (H := TorusL2 N L) (ι := Direction N))
    (hdiag : FiniteSimultaneousDiagonalizationStatement) (hid : BlockHeatTraceStatement)
    (hweight : GroupedWeightedHeatStatement) (hdiff : FiniteExponentialDerivativeStatement)
    (hmajor : HeatDerivativeMajorantStatement) (hsum : DominatedC2SeriesStatement) :
    TracePackageStatement := by
  intro N hN L a T ha hne B hB hH hE hcore
  have hi := hid hspec hheat htrace hdiag N hN L a T ha hne B hB hH hcore
  have hb := hdiff hdiag N L a B hB hH hE (inverseTemperature T)
  obtain ⟨hsummable, huniform, hsmooth⟩ := hsum _
    (hmajor hweight hheat N hN L a ha hne B hB (inverseTemperature T) hb)
  have hpart : ContDiff ℝ 2 (blockPartition B (inverseTemperature T)) :=
    (gaussianPrefactorC2 N L (inverseTemperature T)).mul hsmooth
  have hZ : ∀ ϑ, torusPartition N L a T ϑ ≠ 0 ∧ torusPartition N L a T ϑ ≠ ⊤ := by
    intro ϑ
    have h := hheat N hN L a ha hne ϑ T.val⁻¹ (inv_pos.mpr T.property)
    exact ⟨ne_of_gt h.1, h.2.1⟩
  have hreal : ContDiff ℝ 2 (fun ϑ => (torusPartition N L a T ϑ).toReal) := by
    have heq : (fun ϑ => (torusPartition N L a T ϑ).toReal) =
        (fun ϑ => (blockPartition B (inverseTemperature T) ϑ).re) := by
      funext ϑ
      exact congrArg Complex.re (hi ϑ).2
    rw [heq]
    exact Complex.reCLM.contDiff.comp hpart
  exact ⟨fun ϑ => ⟨(hZ ϑ).1, (hZ ϑ).2, (hi ϑ).2⟩,
    ⟨hsummable, huniform, hpart⟩, vectorFreeEnergyC2 N L a T hZ hreal⟩

end SFLean.Full.Response

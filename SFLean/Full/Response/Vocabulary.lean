module

public import SFLean.Full.Defs.Operators.Spectral
public import SFLean.Full.Defs.Paths.Observables
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

/-! Finite energy blocks and the concrete observables for P:1434–1494. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

def inverseTemperature (T : Temperature) : Paths.Duration :=
  ⟨T.val⁻¹, inv_pos.mpr T.property⟩

def firstWinding (N : ℕ) (L : Length) (s : Paths.Sample N L) : ℝ :=
  Paths.winding N L s 0

def windingVariance (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  ProbabilityTheory.variance (firstWinding N L) (Paths.bose N L a (inverseTemperature T))

def jetTranslate {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (z : R3) (u : TorusJet N L) :
    TorusJet N L := makeJet (U z (scalar u)) (fun p => U z (gradient u p))

def IsTranslation {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) : Prop :=
  (∀ z f, (fun X => U z f X) =ᵐ[torusLaw N L]
    (fun X => f (Paths.translate N L (-z) X))) ∧
  (∀ f, U 0 f = f) ∧ (∀ z w f, U (z + w) f = U z (U w f)) ∧
  ∀ f, Continuous (fun z => U z f)

def FormTranslationInvariant {N : ℕ} {L : Length} (a : ℝ)
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) : Prop :=
  (∀ z u, u ∈ torusFormDomain N L a ↔ jetTranslate U z u ∈ torusFormDomain N L a) ∧
  ∀ z v u, v ∈ torusFormDomain N L a → u ∈ torusFormDomain N L a →
    kineticPair (jetTranslate U z v) (jetTranslate U z u) = kineticPair v u

def TranslationCommutes {N : ℕ} {L : Length} (a : ℝ)
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) : Prop :=
  ∀ z (f g : torusSpace N L a), (f, g) ∈ weakGraph (torusFormDomain N L a) kineticPair →
    ∃ f' g' : torusSpace N L a,
      (f' : TorusL2 N L) = U z (f : TorusL2 N L) ∧
      (g' : TorusL2 N L) = U z (g : TorusL2 N L) ∧
      (f', g') ∈ weakGraph (torusFormDomain N L a) kineticPair

/-- Only data are stored; spectral and differential laws are separate propositions. -/
structure EnergyBlocks (N : ℕ) (L : Length) (a : ℝ) where
  energy : ℕ → ℝ
  size : ℕ → ℕ
  vector : (k : ℕ) → Fin (size k) → TorusJet N L
  momentum : (k : ℕ) → Fin 3 → Matrix (Fin (size k)) (Fin (size k)) ℂ

def blockJet {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) : TorusJet N L := ∑ i, c i • B.vector k i

def blockScalar {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) : TorusL2 N L := scalar (blockJet B k c)

def energyVectors (N : ℕ) (L : Length) (a e : ℝ) : Set (TorusL2 N L) :=
  {f | ∃ u ∈ torusFormDomain N L a, scalar u = f ∧
    ∀ v ∈ torusFormDomain N L a, kineticPair v u = (e : ℂ) * inner ℂ (scalar v) f}

def SpectralBlocks {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) : Prop :=
  StrictMono B.energy ∧ (∀ k, 0 ≤ B.energy k ∧ 0 < B.size k) ∧
  (∀ k i, B.vector k i ∈ torusFormDomain N L a) ∧
  Orthonormal ℂ (fun i : Σ k, Fin (B.size k) => scalar (B.vector i.1 i.2)) ∧
  (Submodule.span ℂ (Set.range (fun i : Σ k, Fin (B.size k) =>
    scalar (B.vector i.1 i.2)))).topologicalClosure = physicalSpace (torusFormDomain N L a) ∧
  (∀ k, Set.range (blockScalar B k) = energyVectors N L a (B.energy k)) ∧
  ∀ e f, f ∈ energyVectors N L a e → f ≠ 0 → ∃ k, B.energy k = e

def blockMomentum {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (z : R3) : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ :=
  ∑ b : Fin 3, (z b : ℂ) • B.momentum k b

def HermitianMomenta {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) : Prop :=
  (∀ k b, (B.momentum k b).IsHermitian) ∧
  ∀ k b c, Commute (B.momentum k b) (B.momentum k c)

def TranslationBlocks {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a) : Prop :=
  ∀ k z c, U z (blockScalar B k c) =
    blockScalar B k ((NormedSpace.exp (-Complex.I • blockMomentum B k z)).mulVec c)

def MomentumDerivatives {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) : Prop :=
  ∀ k b c, blockScalar B k ((B.momentum k b).mulVec c) =
    -Complex.I • ∑ j : Fin N, gradient (blockJet B k c) (j, b)

def MomentumEnergyBound {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) : Prop :=
  ∀ k c, (∑ b : Fin 3, ‖blockScalar B k ((B.momentum k b).mulVec c)‖ ^ 2) ≤
    (N : ℝ) * B.energy k * ‖blockScalar B k c‖ ^ 2

def blockHamiltonian {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (ϑ : R3) : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ :=
  ((B.energy k + N * ‖ϑ‖ ^ 2 / L.val ^ 2 : ℝ) : ℂ) • 1 +
    ((2 / L.val : ℝ) : ℂ) • blockMomentum B k ϑ

def TwistedBlockAction {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) : Prop :=
  ∀ k ϑ c v, v ∈ torusFormDomain N L a →
    blockJet B k c ∈ torusFormDomain N L a ∧
    twistedPair ϑ v (blockJet B k c) =
      inner ℂ (scalar v) (blockScalar B k ((blockHamiltonian B k ϑ).mulVec c))

def finiteBlockGraph {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) (ϑ : R3) :
    Set (torusSpace N L a × torusSpace N L a) :=
  {fg | ∃ s : Finset ℕ, ∃ c : (k : ℕ) → Fin (B.size k) → ℂ,
    (fg.1 : TorusL2 N L) = ∑ k ∈ s, blockScalar B k (c k) ∧
    (fg.2 : TorusL2 N L) = ∑ k ∈ s,
      blockScalar B k ((blockHamiltonian B k ϑ).mulVec (c k))}

def BlockOperatorCore {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) : Prop :=
  ∀ ϑ, weakGraph (torusFormDomain N L a) (twistedPair ϑ) = closure (finiteBlockGraph B ϑ)

def blockTraceTerm {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) (ϑ : R3) (k : ℕ) : ℂ :=
  (Real.exp (-β.val * B.energy k) : ℂ) *
    Matrix.trace (NormedSpace.exp (((-2 * β.val / L.val : ℝ) : ℂ) • blockMomentum B k ϑ))

def blockPartition {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) (ϑ : R3) : ℂ :=
  (Real.exp (-β.val * N * ‖ϑ‖ ^ 2 / L.val ^ 2) : ℂ) * ∑' k, blockTraceTerm B β ϑ k

def overlapTraceTerm {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) (v : R3) (k : ℕ) : ℂ :=
  (Real.exp (-β.val * B.energy k) : ℂ) *
    Matrix.trace (NormedSpace.exp (Complex.I • blockMomentum B k v))

def momentumTerm {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) (j k : ℕ) : ℝ :=
  Real.exp (-β.val * B.energy k) * (Matrix.trace (B.momentum k 0 ^ j)).re

def momentumMoment {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (T : Temperature) (j : ℕ) : ℝ :=
  (∑' k, momentumTerm B (inverseTemperature T) j k) / (torusPartition N L a T 0).toReal

def BlockSeriesC2 {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) : Prop :=
  (∀ j : ℕ, j ≤ 2 → ∀ ϑ, Summable
    (fun k => iteratedFDeriv ℝ j (fun x => blockTraceTerm B β x k) ϑ)) ∧
  (∀ j : ℕ, j ≤ 2 → ∀ r : ℝ, 0 < r →
    TendstoUniformlyOn
      (fun n ϑ => ∑ k ∈ Finset.range n, iteratedFDeriv ℝ j (fun x => blockTraceTerm B β x k) ϑ)
      (fun ϑ => ∑' k, iteratedFDeriv ℝ j (fun x => blockTraceTerm B β x k) ϑ)
      atTop (Metric.closedBall (0 : R3) r)) ∧
  ContDiff ℝ 2 (blockPartition B β)

end SFLean.Full.Response

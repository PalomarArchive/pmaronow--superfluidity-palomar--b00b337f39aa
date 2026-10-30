module

public import SFLean.Full.Normal.Adapter
public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Normal.Targets
public import SFLean.Statements.Normal.Ch01

@[expose] public section

/-! Explicit hypotheses connecting cycles, paths, operators, and winding response. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Defs.Paths

def PathTraceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), 0 < a →
    (allowed N L a).Nonempty → canonicalHeat N L a β.val = partition N L a β

def PathProbabilityStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), 0 < a →
    (allowed N L a).Nonempty → IsProbabilityMeasure (bose N L a β)

def L4BasicStatement (C : CycleMap) : Prop := SFLean.Normal.BasicStatement (gas C)
def L4MGFStatement (C : CycleMap) : Prop := SFLean.Normal.Thm310MGFStatement (gas C)
def L4SymmetryStatement (C : CycleMap) : Prop := SFLean.Normal.Thm310SymStatement (gas C)
def L4ResponseStatement (C : CycleMap) : Prop := SFLean.Normal.PCStatement (gas C)
def L4CycleInequalityStatement (C : CycleMap) : Prop := SFLean.Normal.Lemma42Statement (gas C)
def L4SectorStatement (C : CycleMap) : Prop := SFLean.Normal.Lemma43iStatement (gas C)
def L4WindingSumStatement (C : CycleMap) : Prop := SFLean.Normal.Lemma43iiStatement (gas C)
def L4CountMeasurableStatement (C : CycleMap) : Prop :=
  SFLean.Normal.CycleCountMeasurableStatement (gas C)

/-- Integer winding is established before floor is used to instantiate L4. -/
def IntegerWindingStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    ∀ᵐ s ∂bose N L a β, winding N L s = integerVector (integerWinding N L s)

/-- WRESP's physical curvature and Pollock--Ceperley input, P:1467–1494. -/
def ResponseIdentityStatement : Prop :=
  ∀ (N : ℕ) (_hN : 0 < N) (L : Length) (a T : ℝ), 0 < a → 0 < T →
    (allowed N L a).Nonempty → PhysicalMemLp N L a T ∧
      ContDiffAt ℝ 2 (Operators.torusFreeEnergy N L a (durationOfReal T)) 0 ∧
      response N L.val a T = T * L.val ^ 2 / (2 * N) * PhysicalVariance N L a T

/-- This transport only changes carrier and the a.e. integer representative. -/
def CarrierTransportStatement (C : CycleMap) : Prop :=
  ∀ (N : ℕ) (L : Length) (a T : ℝ), 0 < T →
    SFLean.Normal.Std (gas C) N L.val a T⁻¹ →
    (PhysicalMemLp N L a T ↔
      MemLp (SFLean.Normal.W1 (gas C) N L.val a T⁻¹) 2 ((gas C).μ N L.val a T⁻¹)) ∧
    PhysicalVariance N L a T =
      ProbabilityTheory.variance (SFLean.Normal.W1 (gas C) N L.val a T⁻¹)
        ((gas C).μ N L.val a T⁻¹) ∧
    PhysicalProbability N L a T =
      ((gas C).μ N L.val a T⁻¹).real {s | (gas C).W N L.val a T⁻¹ s ≠ 0}

def CarrierTransportAssemblyStatement (C : CycleMap) : Prop :=
  IntegerWindingStatement → L4MGFStatement C → CarrierTransportStatement C

def L4HeadlineTransportStatement (C : CycleMap) : Prop :=
  CarrierTransportStatement C → SFLean.Normal.ThmMainNormalStatement (gas C) →
    ThmMainNormalStatement

end SFLean.Full.Normal

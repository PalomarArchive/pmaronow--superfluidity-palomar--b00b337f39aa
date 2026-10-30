module

public import SFLean.Full.Magnetic.AnalyticVocabulary

@[expose] public section

/-! R0: chart, named laws, smooth jets, and buffered open-set reduction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def R01CellStatement : Prop :=
  ∀ (N : ℕ) (M : Length), IsOpen (cell N M) ∧
    Set.InjOn (Paths.projectConfiguration N M) (interiorCube N M) ∧
    ∀ p : Problem, p.N = N → p.M = M → ∀ x ∈ survival p,
      Valid p → ∀ s, chartPath p x s = Paths.representative p.N p.M (x s)

def R02NamedLawsStatement : Prop :=
  (∀ N M, Paths.torusLebesgue N M = Operators.torusLaw N M) ∧
  ∀ N, (Paths.configurationLebesgue N).map startAmbient = Operators.ambientLaw N

def R03ChartIsometryStatement : Prop :=
  R01CellStatement → R02NamedLawsStatement →
  ∀ p, Valid p → ∃ E F, ChartMaps p E F

def R04TestTransportStatement : Prop :=
  R01CellStatement → R02NamedLawsStatement →
  ∀ p, Valid p → ∀ E F, ChartMaps p E F →
    jetTransport p E '' euclideanSmoothJets p.N (euclideanDomain p) = smoothJets p

def R04ClosureTransportStatement : Prop :=
  R04TestTransportStatement → ∀ p, Valid p → ∀ E F, ChartMaps p E F →
    jetTransport p E '' euclideanFormDomain p.N (euclideanDomain p) = formDomain p

def R05ContinuousKillingStatement : Prop :=
  R01CellStatement → ∀ p, Valid p → ∀ β X Y,
    X ∈ p.domain → Y ∈ p.domain →
    ∀ᵐ x ∂Paths.euclideanBridge p.N β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y),
      (∀ s, Paths.projectConfiguration p.N p.M (x s) ∈ p.domain) ↔
      (∀ s, startAmbient (x s) ∈ euclideanDomain p)

def R06BufferedGeometryStatement : Prop :=
  ∀ p, Valid p →
    (∀ n, IsOpen (buffered p n) ∧ closure (buffered p n) ⊆ p.domain ∧
      Valid (bufferedProblem p n)) ∧
    (⋃ n, buffered p n) = p.domain ∧
    (⋃ n, survival (bufferedProblem p n)) = survival p

def R07ClosedSupportStatement : Prop :=
  ∀ p, Valid p → ∀ (C : Set (State p)), IsClosed C → C ⊆ p.domain →
    ∀ u ∈ formDomain (freeProblem p),
      Supported (Operators.torusLaw p.N p.M) C (Operators.scalar u) → u ∈ formDomain p

def R08JetExhaustionStatement : Prop :=
  R06BufferedGeometryStatement → ∀ p, Valid p →
    closure (⋃ n, formDomain (bufferedProblem p n)) = formDomain p

def R09LinearGraphStatement : Prop :=
  ∀ p, Valid p →
    (∃ Q : Submodule ℂ (Jet p), (Q : Set (Jet p)) = formDomain p) ∧
    Set.InjOn Operators.scalar (formDomain p)

def R0Statement : Prop :=
  ∀ p, Valid p → ∃ E F, ChartMaps p E F ∧
    jetTransport p E '' euclideanFormDomain p.N (euclideanDomain p) = formDomain p

def SurvivalMeasurableStatement : Prop :=
  ∀ p, Valid p → MeasurableSet (survival p)

theorem survivalMeasurable : SurvivalMeasurableStatement := by
  intro p hp
  have he : survival p = {x : Path p | Set.range x ⊆ p.domain} := by
    ext x
    simp only [survival, mem_ofPred_eq, Set.range_subset_iff]
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_range_subset hp.2.1).measurableSet

theorem assemble_R0 (hcell : R01CellStatement) (hlaws : R02NamedLawsStatement)
    (hchart : R03ChartIsometryStatement) (htest : R04TestTransportStatement)
    (hclosure : R04ClosureTransportStatement) : R0Statement := by
  intro p hp
  obtain ⟨E, F, hEF⟩ := hchart hcell hlaws p hp
  exact ⟨E, F, hEF, hclosure htest p hp E F hEF⟩

end SFLean.Full.Magnetic

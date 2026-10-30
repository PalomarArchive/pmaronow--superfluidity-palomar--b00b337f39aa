module

public import SFLean.Full.Magnetic.GeneratorNodes

@[expose] public section

/-! N13: the magnetic graph step, split before and after buffering. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N13LaplaceIntegrableStatement : Prop :=
  ∀ p, SemigroupPackage p → ∀ f,
    IntegrableOn (fun t : ℝ => Real.exp (-t) • shiftedTransition p (max 0 t) f)
      (Ioi 0) Operators.realLebesgue

def N13PhaseReflectionStatement : Prop :=
  N7FreeMomentStatement → N8ConstructionStatement → ∀ p, Regular p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : Hilbert p) (h : ℝ), 0 < h → h ≤ 1 →
      heatDefect p h u ≤ 4 * magneticDefect (bufferedProblem p n) h u + C*h*‖u‖^2

def N13LaplaceDefectStatement : Prop :=
  ∀ p, SemigroupPackage p → ∀ f (h : ℝ), 0 < h → h ≤ 1 →
    ‖laplace p f‖ ≤ ‖f‖ ∧
    magneticDefect p h (laplace p f) ≤ 2 * Real.exp 1 * h * ‖f‖^2

def N13UniformHeatBoundStatement : Prop :=
  N13PhaseReflectionStatement → N13LaplaceDefectStatement →
  N7FreeMomentStatement → N8ConstructionStatement →
  (∀ p, Valid p → SemigroupPackage p) → R06BufferedGeometryStatement →
  ∀ p, Regular p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n (f : Hilbert p) (h : ℝ),
    0 < h → h ≤ 1 →
    heatDefect p h (laplace (bufferedProblem p n) f) ≤ C*h*‖f‖^2

def N13FreeGraphLiftStatement : Prop :=
  ∀ p (u : Hilbert p) (C : ℝ), 0 ≤ C →
    (∀ h : ℝ, 0 < h → h ≤ 1 → heatDefect p h u ≤ C*h) →
    ∃ v ∈ formDomain (freeProblem p), Operators.scalar v = u ∧ ‖v‖^2 ≤ ‖u‖^2 + C

def N13BufferedSupportStatement : Prop :=
  N8SupportStatement → N8ConstructionStatement → R06BufferedGeometryStatement →
  (∀ p, Valid p → SemigroupPackage p) →
  ∀ p, Regular p → ∀ n f,
    Supported (Operators.torusLaw p.N p.M) (closure (buffered p n))
      (laplace (bufferedProblem p n) f)

def N13BufferedLimitStatement : Prop :=
  N8ConstructionStatement → R06BufferedGeometryStatement →
  (∀ p, Valid p → SemigroupPackage p) →
  ∀ p, Regular p → ∀ f,
    Tendsto (fun n => laplace (bufferedProblem p n) f) atTop (𝓝 (laplace p f))

def N13WeakClosedGraphStatement : Prop :=
  R09LinearGraphStatement → ∀ p, Valid p → ∀ (v : ℕ → Jet p) (u : Hilbert p) (C : ℝ),
    (∀ n, v n ∈ formDomain p) → (∀ n, ‖v n‖ ≤ C) →
    Tendsto (fun n => Operators.scalar (v n)) atTop (𝓝 u) →
    ∃ w ∈ formDomain p, Operators.scalar w = u ∧ ‖w‖ ≤ C

def N13GraphStatement : Prop :=
  ∀ p, Regular p → ∀ f, ∃ u ∈ formDomain p, Operators.scalar u = laplace p f

def N13GraphAssemblyStatement : Prop :=
  N13UniformHeatBoundStatement → N13PhaseReflectionStatement → N13LaplaceDefectStatement →
  N13FreeGraphLiftStatement → N13BufferedSupportStatement → N13BufferedLimitStatement →
  N13WeakClosedGraphStatement → N7FreeMomentStatement → N8ConstructionStatement →
  N8SupportStatement → (∀ p, Valid p → SemigroupPackage p) →
  R06BufferedGeometryStatement → R07ClosedSupportStatement → R09LinearGraphStatement →
  N13GraphStatement

end SFLean.Full.Magnetic

module

public import SFLean.Full.Magnetic.ResponseNodes
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-! The common-domain Gibbs variational argument for nonnegative inertia. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

structure Trial (g : Gas) where
  weights : ℕ → ℝ
  jets : ℕ → Operators.ContainerJet g.N

def entropyTerm (x : ℝ) : ℝ := if 0 < x then -x * Real.log x else 0

def ValidTrial (g : Gas) (s : Trial g) : Prop :=
  (∀ k, 0 ≤ s.weights k) ∧ Summable s.weights ∧ (∑' k, s.weights k) = 1 ∧
  Orthonormal ℂ (fun k => Operators.scalar (s.jets k)) ∧
  (∀ k, 0 < s.weights k → s.jets k ∈ gasDomain g) ∧
  Summable (fun k => s.weights k * Operators.kinetic (s.jets k)) ∧
  Summable (fun k => entropyTerm (s.weights k))

def trialAngular (g : Gas) (center : R3) (s : Trial g) : R3 :=
  WithLp.toLp 2 (fun i => ∑' k, s.weights k *
    (Operators.angularPair (EuclideanSpace.basisFun (Fin 3) ℝ i) center (s.jets k) (s.jets k)).re)

def trialFreeEnergy (g : Gas) (center : R3) (s : Trial g) (field : R3) : ℝ :=
  (∑' k, s.weights k * Operators.kinetic (s.jets k)) - inner ℝ field (trialAngular g center s) -
    g.temperature.val * ∑' k, entropyTerm (s.weights k)

def N22TrialAngularSummabilityStatement : Prop :=
  N20AngularBoundStatement → N20AngularIntegrabilityStatement →
  ∀ g, ValidGas g → ∀ center (s : Trial g), ValidTrial g s → ∀ i,
    Summable (fun k => s.weights k *
      (Operators.angularPair (EuclideanSpace.basisFun (Fin 3) ℝ i) center (s.jets k) (s.jets k)).re)

def N22EntropyLowerBoundStatement : Prop :=
  N22TrialAngularSummabilityStatement → N20AngularBoundStatement → N20AngularIntegrabilityStatement →
  ContainerTraceStatement → ∀ g, ValidGas g → ∀ center (s : Trial g), ValidTrial g s → ∀ field,
    rotatingEnergy g center field ≤ trialFreeEnergy g center s field

def N22GibbsTrialStatement : Prop :=
  ContainerTraceStatement → N20AngularBoundStatement → N20AngularIntegrabilityStatement →
  ∀ g, ValidGas g → ∀ center field, ∃ s : Trial g, ValidTrial g s ∧
    rotatingEnergy g center field = trialFreeEnergy g center s field

def N22VariationalStatement : Prop :=
  ∀ g, ValidGas g → ∀ center,
    (∀ s : Trial g, ValidTrial g s → ∀ field,
      rotatingEnergy g center field ≤ trialFreeEnergy g center s field) ∧
    ∀ field, ∃ s : Trial g, ValidTrial g s ∧
      rotatingEnergy g center field = trialFreeEnergy g center s field

def N22ConcavityStatement : Prop :=
  ∀ g, ValidGas g → ∀ center, ConcaveOn ℝ Set.univ (rotatingEnergy g center)

def N22ConcaveHessianStatement : Prop :=
  N22ConcavityStatement → ∀ g, ValidGas g → ∀ center,
    ContDiff ℝ 2 (rotatingEnergy g center) → TensorNonnegative (inertiaTensor g center)

theorem assemble_variational (hangular : N22TrialAngularSummabilityStatement)
    (hbound : N20AngularBoundStatement) (hint : N20AngularIntegrabilityStatement)
    (htrace : ContainerTraceStatement) (hlower : N22EntropyLowerBoundStatement)
    (hgibbs : N22GibbsTrialStatement) : N22VariationalStatement := by
  intro g hg center
  exact ⟨hlower hangular hbound hint htrace g hg center, hgibbs htrace hbound hint g hg center⟩

theorem trial_affine (g : Gas) (center : R3) (s : Trial g)
    (x y : R3) (a b : ℝ) (hab : a+b=1) :
    trialFreeEnergy g center s (a • x + b • y) =
      a * trialFreeEnergy g center s x + b * trialFreeEnergy g center s y := by
  simp only [trialFreeEnergy, inner_add_left, real_inner_smul_left]
  have hb : b = 1-a := by linarith
  rw [hb]
  ring

theorem assemble_concavity (hvar : N22VariationalStatement) : N22ConcavityStatement := by
  intro g hg center
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨s, hs, he⟩ := (hvar g hg center).2 (a • x + b • y)
  have hx := (hvar g hg center).1 s hs x
  have hy := (hvar g hg center).1 s hs y
  rw [he, trial_affine g center s x y a b hab]
  simpa only [smul_eq_mul] using add_le_add
    (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

end SFLean.Full.Magnetic

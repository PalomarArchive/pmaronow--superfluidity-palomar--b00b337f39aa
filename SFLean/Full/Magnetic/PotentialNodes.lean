module

public import SFLean.Full.Magnetic.FKTargets

@[expose] public section

/-! Bounded Borel potentials are reached without a continuity hypothesis in FK. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic

def withPotential (p : Problem) (V : State p → ℝ) : Problem := {p with potential := V}

def PotentialApproximation (p : Problem) (V : ℕ → State p → ℝ) : Prop :=
  (∀ n, Continuous (V n) ∧ ∀ X, |V n X| ≤ p.bound) ∧
  ∀ᵐ X ∂SFLean.Full.Operators.torusLaw p.N p.M,
    Tendsto (fun n => V n X) atTop (𝓝 (p.potential X))

def N15PotentialApproximationStatement : Prop :=
  ∀ p, Valid p → ∃ V, PotentialApproximation p V ∧
    ∀ n, Regular (withPotential p (V n))

def N15OccupationConvergenceStatement : Prop :=
  ∀ p, Valid p → ∀ V, PotentialApproximation p V → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂freeLaw p t,
      Tendsto (fun n => potentialIntegral (withPotential p (V n)) t x) atTop
        (𝓝 (potentialIntegral p t x))

def N15TransitionLimitStatement : Prop :=
  N8ConstructionStatement → N15OccupationConvergenceStatement →
  ∀ p, Valid p → ∀ V, PotentialApproximation p V → ∀ t : ℝ, 0 < t → ∀ f,
    Tendsto (fun n => transition (withPotential p (V n)) t f) atTop (𝓝 (transition p t f))

def N15FormResolventLimitStatement : Prop :=
  N14ResolventStatement → N14IntegrabilityStatement → N14CoercivityStatement →
  ∀ p, Valid p → ∀ V, PotentialApproximation p V → ∀ f,
    Tendsto (fun n => resolvent (withPotential p (V n)) f) atTop (𝓝 (resolvent p f))

def N15FunctionalCalculusLimitStatement : Prop :=
  ∀ p, Valid p → ∀ V, PotentialApproximation p V →
    (∀ f, Tendsto (fun n => resolvent (withPotential p (V n)) f) atTop (𝓝 (resolvent p f))) →
    (∀ n, ResolventSpec (withPotential p (V n)) (resolvent (withPotential p (V n)))) →
    ResolventSpec p (resolvent p) → ∀ t : ℝ, 0 < t → ∀ f,
    Tendsto (fun n => formHeat (withPotential p (V n)) t f) atTop (𝓝 (formHeat p t f))

theorem assemble_boundedFK (hfk : RegularFKStatement) (happrox : N15PotentialApproximationStatement)
    (h8 : N8ConstructionStatement) (hocc : N15OccupationConvergenceStatement)
    (hpath : N15TransitionLimitStatement) (hres : N14ResolventStatement)
    (hint : N14IntegrabilityStatement) (hcoerc : N14CoercivityStatement)
    (hform : N15FormResolventLimitStatement) (hcfc : N15FunctionalCalculusLimitStatement) :
    MagneticFKStatement := by
  intro p hp t ht
  obtain ⟨V, hV, hreg⟩ := happrox p hp
  apply ContinuousLinearMap.ext
  intro f
  have hP := hpath h8 hocc p hp V hV t ht f
  have hH := hcfc p hp V hV (hform hres hint hcoerc p hp V hV)
    (fun n => hres _ (hreg n).1) (hres p hp) t ht f
  have heq : (fun n => transition (withPotential p (V n)) t f) =
      (fun n => formHeat (withPotential p (V n)) t f) := by
    funext n
    rw [hfk _ (hreg n) t ht]
  rw [heq] at hP
  exact tendsto_nhds_unique hP hH

end SFLean.Full.Magnetic

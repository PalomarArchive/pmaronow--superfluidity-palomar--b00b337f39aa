module

public import SFLean.Full.Contrib.RESID406.Model
public import SFLean.W.RESID313.NativeSector

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.RESID406
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib RESID406 RESID313

theorem potential_measurable (a : CMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) : Measurable (potential a W σ) := by
  unfold potential
  exact measurable_const.sub (Finset.measurable_sum _ fun i _ =>
    hW.1.comp (measurable_pi_apply i))

theorem potential_bound (a : CMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N) :
    |potential a W σ X| ≤ energyBound a := by
  have hs0 : 0 ≤ ∑ i, W (X i) := Finset.sum_nonneg (fun i _ => (hW.2.1 (X i)).1)
  have hs1 : (∑ i, W (X i)) ≤ (a.q.N : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin a.q.N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hW.2.1 (X i)).2)
      _ = (a.q.N : ℝ) := by simp
  have hg : |sectorGap a.geometry σ| ≤ ∑ τ : Assignment a.q.N (a.nstar + 1), |sectorGap a.geometry τ| :=
    Finset.single_le_sum (f := fun τ : Assignment a.q.N (a.nstar + 1) => |sectorGap a.geometry τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  unfold potential energyBound
  rw [abs_le]
  have hh := abs_nonneg (sectorGap a.geometry σ)
  have hl := neg_abs_le (sectorGap a.geometry σ)
  have hu := le_abs_self (sectorGap a.geometry σ)
  constructor <;> linarith

theorem euclideanPotential_measurable (a : CMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) : Measurable (euclideanPotential a W σ) :=
  (potential_measurable a W hW σ).comp (SFLean.Full.W.RESID310.unflatten a.q.N).continuous.measurable

theorem periodicPotential_measurable (a : CMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W) (L : Length)
    (σ : Assignment a.q.N (a.nstar + 1)) : Measurable (periodicPotential a W L σ) :=
  (potential_measurable a W hW σ).comp (SFLean.Full.W.RESID311.representative_preserving a.q.N L).measurable

end SFLean.Full.W.RESID406

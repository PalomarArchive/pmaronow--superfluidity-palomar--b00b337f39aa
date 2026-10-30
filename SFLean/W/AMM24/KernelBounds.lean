module

public import SFLean.Full.Contrib.AMM24.HalfKernel
public import SFLean.W.AMM.Field

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM24

open SFLean.Full.Contrib.AMM
open SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

theorem mixedFieldKernel_zero (a : Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedFieldKernel a (fun _ => 0) u σ X Y = a.pathJob.sectorENN u σ X Y := by
  simp only [mixedFieldKernel, timePotential, Finset.sum_const_zero,
    integral_zero, ite_self, mul_zero, Real.exp_zero,
    ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ]
  rfl

theorem mixedFieldKernel_le (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) :
    mixedFieldKernel a W u σ X Y ≤
      ENNReal.ofReal (Real.exp (u * a.q.N)) * a.pathJob.sectorENN u σ X Y := by
  unfold mixedFieldKernel SFLean.Full.Fix2.SAND.PathJob.sectorENN
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-u * sectorGap a.pathJob.geometry σ)) *
        ∫⁻ _w in {w | ∀ v : SFLean.Full.Defs.Paths.Time,
          (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry
            (w i v 0)) ∈ colorAllowed a.pathJob.geometry σ},
          ENNReal.ofReal (Real.exp (u * a.q.N))
          ∂Measure.pi (fun i => freeBridge (SFLean.Full.Contrib.SUPT.native a.q).geometry 1
            (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)) := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro w
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (SFLean.Full.W.AMM.TimePotentialBoundStatement_holds
          (SFLean.Full.Contrib.SUPT.native a.q).geometry W hW a.q.N
          (SFLean.Full.W.F2SAN005.assemblePaths a.q.N w)).2 hu
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      ac_rfl

theorem mixedFieldKernel_ne_top (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) : mixedFieldKernel a W u σ X Y ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (SFLean.Full.W.F2SAN009.sectorENN_ne_top a.pathJob u σ X Y))
    (mixedFieldKernel_le a W hW u hu σ X Y)

theorem symmetricMixedKernel_ne_top (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) : symmetricMixedKernel a W u σ τ X Y ≠ ⊤ := by
  unfold symmetricMixedKernel
  apply ENNReal.mul_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero a.q.N
  · apply ENNReal.sum_ne_top.mpr
    intro π _
    split_ifs
    · exact mixedFieldKernel_ne_top a W hW u hu σ X (fun i => Y (π.symm i))
    · exact ENNReal.zero_ne_top

end SFLean.Full.W.AMM24

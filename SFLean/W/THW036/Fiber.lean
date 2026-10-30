module

public import SFLean.W.THW036.Cutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW036

open SFLean.Full.Thermal.Energy

theorem rawOrbital_sq_integrable {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (X : Config j) :
    Integrable (fun y => rawOrbital g r w X y ^ 2) (pointLaw g) := by
  have hc : Continuous (fun y => rawOrbital g r w X y ^ 2) :=
    ((continuous_rawOrbital g r w hw.1.continuous).comp
      (continuous_const.prodMk continuous_id)).pow 2
  apply hw.2.2.1.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      rawOrbital_sq_le g r w X y)

theorem fiberMass_nonneg {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) : 0 ≤ fiberMass g r w X :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem fiberMass_le_one {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (X : Config j) : fiberMass g r w X ≤ 1 := by
  rw [← hw.2.2.2.1]
  apply integral_mono (rawOrbital_sq_integrable g r w hw X) hw.2.2.1
  exact rawOrbital_sq_le g r w X

theorem continuous_fiberMass {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) : Continuous (fiberMass (j := j) g r w) := by
  apply continuous_of_dominated (bound := fun y => w.value y ^ 2)
  · intro X
    exact (rawOrbital_sq_integrable g r w hw X).aestronglyMeasurable
  · intro X
    exact Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
        rawOrbital_sq_le g r w X y)
  · exact hw.2.2.1
  · apply Filter.Eventually.of_forall
    intro y
    exact ((continuous_rawOrbital g r w hw.1.continuous).comp
      (continuous_id.prodMk continuous_const)).pow 2

theorem continuous_normalizedOrbital {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) :
    Continuous (fun p : Config j × Point => normalizedOrbital g r w p.1 p.2) := by
  apply (continuous_rawOrbital g r w hw.1.continuous).div
  · exact ((Real.continuous_sqrt.comp (continuous_fiberMass g r w hw)).comp
      continuous_fst).max continuous_const
  · intro p
    exact ne_of_gt (normalizedOrbital_denominator_pos g r w p.1)

theorem normalizedOrbital_sq_integrable {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (X : Config j) :
    Integrable (fun y => normalizedOrbital g r w X y ^ 2) (pointLaw g) := by
  have hc : Continuous (fun y => normalizedOrbital g r w X y ^ 2) :=
    ((continuous_normalizedOrbital g r w hw).comp
      (continuous_const.prodMk continuous_id)).pow 2
  apply (hw.2.2.1.const_mul 4).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      normalizedOrbital_sq_le g r w X y)

theorem normalizedOrbital_sq_integral {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) :
    (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) =
      fiberMass g r w X / (max (Real.sqrt (fiberMass g r w X)) (1/2)) ^ 2 := by
  simp_rw [normalizedOrbital, div_pow]
  exact integral_div _ _

theorem normalizedOrbital_sq_integral_eq_one {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (X : Config j) (hmass : 3/4 ≤ fiberMass g r w X) :
    (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) = 1 := by
  have hm : 0 ≤ fiberMass g r w X := by linarith
  have hs : (1/2 : ℝ) ≤ Real.sqrt (fiberMass g r w X) := by
    nlinarith [Real.sq_sqrt hm, Real.sqrt_nonneg (fiberMass g r w X)]
  rw [normalizedOrbital_sq_integral, max_eq_left hs, Real.sq_sqrt hm]
  exact div_self (by linarith)

end SFLean.Full.W.THW036

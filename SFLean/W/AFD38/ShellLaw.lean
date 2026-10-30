module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.AFD38

def shellBase : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)

def shellLaw : Measure ℝ :=
  shellBase.withDensity (fun h => ENNReal.ofReal (Real.exp (-h)))

theorem shellLaw_integral (f : ℝ → ℝ) :
    (∫ h, f h ∂shellLaw) = ∫ h, Real.exp (-h) * f h ∂shellBase := by
  rw [shellLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem shellLaw_integrable_iff (f : ℝ → ℝ) :
    Integrable f shellLaw ↔ Integrable (fun h => Real.exp (-h) * f h) shellBase := by
  rw [shellLaw, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem shellLaw_probability : IsProbabilityMeasure shellLaw := by
  constructor
  rw [shellLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  unfold shellBase
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Filter.Eventually.of_forall fun h => (Real.exp_pos (-h)).le)]
  rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

theorem shellLaw_positive : ∀ᵐ h ∂shellLaw, 0 < h := by
  exact (withDensity_absolutelyContinuous shellBase _).ae_le
    (ae_restrict_mem measurableSet_Ioi)

theorem shell_tail (t : ℝ) :
    (∫ h, (if t < h then 1 else 0 : ℝ) ∂shellLaw) = Real.exp (-max 0 t) := by
  rw [shellLaw_integral]
  have he : (fun h : ℝ => Real.exp (-h) * (if t < h then 1 else 0)) =
      (Ioi t).indicator (fun h => Real.exp (-h)) := by
    ext h
    by_cases hh : t < h <;> simp [hh]
  rw [he, integral_indicator measurableSet_Ioi, shellBase,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_comm,
    integral_exp_neg_Ioi]

theorem shell_tail_closed (t : ℝ) :
    (∫ h, (if t ≤ h then 1 else 0 : ℝ) ∂shellLaw) = Real.exp (-max 0 t) := by
  rw [shellLaw_integral]
  have he : (fun h : ℝ => Real.exp (-h) * (if t ≤ h then 1 else 0)) =
      (Ici t).indicator (fun h => Real.exp (-h)) := by
    ext h
    by_cases hh : t ≤ h <;> simp [hh]
  rw [he, integral_indicator measurableSet_Ici, shellBase]
  rw [Measure.restrict_restrict measurableSet_Ici]
  have hs : (Ici t ∩ Ioi 0 : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioi (max 0 t) := by
    have ht : (Ici t : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioi t := Ioi_ae_eq_Ici.symm
    filter_upwards [ht] with h hh
    simp only [mem_Ici, mem_Ioi] at hh
    simp only [mem_inter_iff, mem_Ici, mem_Ioi, max_lt_iff]
    rw [hh]
    exact propext and_comm
  rw [Measure.restrict_congr_set hs, integral_exp_neg_Ioi]

theorem shell_tail_bound (d : ℝ) :
    (∫ h, (if d < h+1 then 1 else 0 : ℝ) ∂shellLaw) ≤
      Real.exp 1 * Real.exp (-d) := by
  have he : (fun h : ℝ => (if d < h+1 then 1 else 0 : ℝ)) =
      fun h => if d-1 < h then 1 else 0 := by
    ext h
    congr 1
    apply propext
    constructor <;> intro hh <;> linarith
  rw [he, shell_tail, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [le_max_right 0 (d-1)]

theorem shell_moment_integrable : Integrable (fun h : ℝ => (h+4)^3) shellLaw := by
  rw [shellLaw_integrable_iff]
  have hp (n : ℕ) : Integrable (fun h : ℝ => Real.exp (-h) * h^n) shellBase := by
    have hh := Real.GammaIntegral_convergent (s := (n : ℝ)+1) (by positivity)
    simpa [shellBase, IntegrableOn, Real.rpow_natCast] using hh
  convert ((((hp 3).add ((hp 2).const_mul 12)).add
    ((hp 1).const_mul 48)).add ((hp 0).const_mul 64)) using 1
  ext h
  dsimp only [Pi.add_apply]
  ring

def shellMoment : ℝ := ∫ h, (h+4)^3 ∂shellLaw

theorem shellMoment_nonneg : 0 ≤ shellMoment := by
  apply integral_nonneg_of_ae
  filter_upwards [shellLaw_positive] with h hh
  positivity

end SFLean.Full.W.AFD38

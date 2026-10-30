module

public import SFLean.W.UFK.TimeInsertion
public import SFLean.W.OPW001.NamedLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK16S
open Contrib.HFKA05

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contraction_apply_tendsto {P : ℝ → H →L[ℂ] H}
    (hP : HeatEvolutionStatement P 0) {A : Type} {l : Filter A}
    {r : A → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) (hr₀ : 0 ≤ r₀)
    (hn : ∀ᶠ a in l, 0 ≤ r a) {v : A → H} {u : H}
    (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun a => P (r a) (v a)) l (𝓝 (P r₀ u)) := by
  have hc : Continuous (fun z : ℝ × H => P (max 0 z.1) z.2) :=
    UFK.contraction_varying_continuous hP (fun z : ℝ × H => max 0 z.1)
      (by fun_prop) (fun _ => le_max_left _ _) Prod.snd continuous_snd
  have hh := hc.continuousAt.tendsto.comp (hr.prodMk_nhds hv)
  have hh' : Tendsto (fun a => P (max 0 (r a)) (v a)) l
      (𝓝 (P r₀ u)) := by
    simpa only [Function.comp_def, max_eq_right hr₀] using hh
  apply hh'.congr'
  filter_upwards [hn] with a ha
  rw [max_eq_right ha]

theorem timeLaw_integral (f : Defs.Paths.Time → H) (hf : Continuous f) :
    (∫ s, f s ∂Fix2.OP.timeLaw) =
      ∫ s in (0 : ℝ)..1, f (Fix2.OP.clampTime s)
        ∂Operators.realLebesgue := by
  have hc : Continuous Fix2.OP.clampTime := by
    apply Continuous.subtype_mk
    fun_prop
  rw [Fix2.OP.timeLaw, integral_map hc.measurable.aemeasurable
    hf.aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one]
  rw [OPW001.realLebesgue_eq]
  exact integral_Icc_eq_integral_Ioc

theorem timeLaw_integral_scaled (f : ℝ → H) (hf : Continuous f) (t : ℝ) :
    t • (∫ s, f (t * s.val) ∂Fix2.OP.timeLaw) =
      ∫ r in (0 : ℝ)..t, f r ∂Operators.realLebesgue := by
  rw [timeLaw_integral _ (by fun_prop)]
  have he : (∫ s in (0 : ℝ)..1, f (t * (Fix2.OP.clampTime s).val)
      ∂Operators.realLebesgue) =
      ∫ s in (0 : ℝ)..1, f (t * s) ∂Operators.realLebesgue := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp only [Fix2.OP.clampTime, min_eq_right hs.2, max_eq_right hs.1]
  rw [he, OPW001.realLebesgue_eq, intervalIntegral.smul_integral_comp_mul_left]
  simp only [mul_zero, mul_one]

end SFLean.Full.W.UFK16S

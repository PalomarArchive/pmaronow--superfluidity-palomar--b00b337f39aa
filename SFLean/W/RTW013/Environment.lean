module

public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.RTW013

open SFLean.Full.Routes

theorem TiltAveragingStatement_holds : SFLean.Full.Routes.TiltAveragingStatement := by
  intro henv Ω _ μ K R Rc P Q ν p c ε hK hRc hμ hν hP hQ hclosed hp hc hε hrare hq
  let _ : MeasurableSpace (List (Cell K)) := ⊤
  let _ : IsProbabilityMeasure μ := hμ
  let _ : IsProbabilityMeasure ν := hν
  have hm : Measurable (fun z : Finset (Cell K) × (List (Cell K) × List (Cell K)) =>
      ENNReal.ofReal (Real.exp (ε * encounter R z.2.1 z.2.2 +
        c * overlap Rc z.1 z.2.1 z.2.2))) := measurable_of_countable _
  have hPQ : Measurable (fun z : Finset (Cell K) × Ω => (z.1, (P z.2, Q z.2))) :=
    measurable_fst.prodMk ((hP.comp measurable_snd).prodMk (hQ.comp measurable_snd))
  have hf := hm.comp hPQ
  dsimp only [Function.comp_def] at hf
  rw [lintegral_lintegral_swap (μ := ν) (ν := μ)
    (f := fun V ω => ENNReal.ofReal (Real.exp (ε * encounter R (P ω) (Q ω) +
      c * overlap Rc V (P ω) (Q ω)))) hf.aemeasurable]
  apply lintegral_mono
  intro ω
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (henv K Rc (P ω) (Q ω) ν p c hK hRc
    (hclosed ω).1 (hclosed ω).2.1 (hclosed ω).2.2.1 (hclosed ω).2.2.2
    hν hp hc hrare hq) _

lemma exp_add_le_half_sum (x y : ℝ) :
    Real.exp (x + y) ≤ (1 / 2 : ℝ) * (Real.exp (2 * x) + Real.exp (2 * y)) := by
  rw [Real.exp_add, show 2 * x = x + x by ring, show 2 * y = y + y by ring,
    Real.exp_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp x - Real.exp y)]

theorem MomentCauchyStatement_holds : SFLean.Full.Routes.MomentCauchyStatement := by
  intro Ω _ μ J S κ ξ C scale ε a hμ hJ hS hnonneg hκ hξ hC hscale hε ha hεκ haξ hbound
  have hB : 0 ≤ 1 + C / scale := by positivity
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmJ : Measurable (fun ω => ENNReal.ofReal (Real.exp (κ * J ω))) := by fun_prop
  have hpoint (ω : Ω) : Real.exp (ε * J ω + a * S ω) ≤
      (1 / 2 : ℝ) * (Real.exp (κ * J ω) + Real.exp (ξ * S ω)) := by
    apply (exp_add_le_half_sum (ε * J ω) (a * S ω)).trans
    apply mul_le_mul_of_nonneg_left _ hhalf
    apply add_le_add <;> apply Real.exp_le_exp.mpr
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hεκ (hnonneg ω).1
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right haξ (hnonneg ω).2
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (Real.exp (κ * J ω)) + ENNReal.ofReal (Real.exp (ξ * S ω))) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul hhalf]
      exact ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ ω, ENNReal.ofReal (Real.exp (κ * J ω)) ∂μ) +
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * S ω)) ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmJ]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (1 + C / scale) + ENNReal.ofReal (1 + C / scale)) :=
      mul_le_mul_right (add_le_add hbound.1 hbound.2) _
    _ = ENNReal.ofReal (1 + C / scale) := by
      rw [← ENNReal.ofReal_add hB hB, ← ENNReal.ofReal_mul hhalf]
      congr 1
      ring

end SFLean.Full.W.RTW013

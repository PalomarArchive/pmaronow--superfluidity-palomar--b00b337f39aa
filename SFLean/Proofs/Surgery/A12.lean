module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

/-!
# Endpoint exponential interpolation

Source: Aronow–Lopatto, commit `edaf382`, `06-surgery.tex`, Lemma 7.13(4)
(`lem:surgery-cross`), statement lines 501–505 and proof lines 525–529.
The law and its endpoint bound are explicit. No sign is imposed on the statistic
or on the excess bound; positivity needed below follows from the endpoint input.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Surgery

/-- Convexity of the exponential between zero and an arbitrary real endpoint. -/
lemma exp_mul_le_endpoint_chord (t x : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * x) ≤ 1 - t + t * Real.exp x := by
  simpa [smul_eq_mul] using
    convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
      (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)

/-- Lemma 7.13(4): the exact generic interpolation contract, with finiteness. -/
theorem node_a12 : NodeA12Statement := by
  intro Ω _ μ hμ X θx b θ hX hθx hθ hθ_le hEndpoint
  let : IsProbabilityMeasure μ := hμ
  have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (θx * X x))) :=
    (hX.const_mul θx).exp.ennreal_ofReal
  have hEndpoint_pos :
      0 < ∫⁻ x, ENNReal.ofReal (Real.exp (θx * X x)) ∂μ := by
    rw [lintegral_pos_iff_support hmeas]
    have hs : Function.support (fun x => ENNReal.ofReal (Real.exp (θx * X x))) =
        Set.univ := by
      ext x
      simp [Function.mem_support, ENNReal.ofReal_pos.mpr (Real.exp_pos (θx * X x)) |>.ne']
    rw [hs, measure_univ]
    exact zero_lt_one
  have hbudget : 0 ≤ 1 + b :=
    (ENNReal.ofReal_pos.mp (hEndpoint_pos.trans_le hEndpoint)).le
  let t : ℝ := θ / θx
  have ht : 0 ≤ t := div_nonneg hθ hθx.le
  have ht1 : t ≤ 1 := (div_le_one hθx).mpr hθ_le
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hscale (x : Ω) : t * (θx * X x) = θ * X x := by
    dsimp [t]
    rw [← mul_assoc, div_mul_cancel₀ θ hθx.ne']
  have hpoint (x : Ω) :
      ENNReal.ofReal (Real.exp (θ * X x)) ≤ ENNReal.ofReal (1 - t) +
        ENNReal.ofReal t * ENNReal.ofReal (Real.exp (θx * X x)) := by
    calc
      _ ≤ ENNReal.ofReal (1 - t + t * Real.exp (θx * X x)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [hscale x] using exp_mul_le_endpoint_chord t (θx * X x) ht ht1
      _ = _ := by
        rw [ENNReal.ofReal_add h1t (mul_nonneg ht (Real.exp_pos _).le),
          ENNReal.ofReal_mul ht]
  have hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (θ * X x)) ∂μ) ≤
      ENNReal.ofReal (1 + t * b) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (1 - t) +
          ENNReal.ofReal t * ENNReal.ofReal (Real.exp (θx * X x)) ∂μ :=
        lintegral_mono hpoint
      _ = ENNReal.ofReal (1 - t) + ENNReal.ofReal t *
          ∫⁻ x, ENNReal.ofReal (Real.exp (θx * X x)) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one, lintegral_const_mul _ hmeas]
      _ ≤ ENNReal.ofReal (1 - t) + ENNReal.ofReal t * ENNReal.ofReal (1 + b) := by
        gcongr
        exact hEndpoint
      _ = ENNReal.ofReal (1 + t * b) := by
        rw [← ENNReal.ofReal_mul ht,
          ← ENNReal.ofReal_add h1t (mul_nonneg ht hbudget)]
        congr 1
        ring
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound, hbound⟩

end SFLean.Surgery

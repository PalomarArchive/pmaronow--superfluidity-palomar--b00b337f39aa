module

public import SFLean.Full.Torus.DilationNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX006

open SFLean.Full.Operators SFLean.Full.Torus

theorem linear_combination_coeFn {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : Lp ℂ 2 μ) (c d : ℂ) :
    (fun X => (c • f + d • g) X) =ᵐ[μ]
      (fun X => c * f X + d * g X) := by
  exact (Lp.coeFn_add (c • f) (d • g)).trans
    ((Lp.coeFn_smul c f).add (Lp.coeFn_smul d g))

theorem twist_scaling_algebra (L s : SFLean.Full.Operators.Length)
    (A t : ℝ) (g f : ℂ) :
    (-Complex.I) * ((A / s.val : ℝ) : ℂ) * g +
        ((t / L.val : ℝ) : ℂ) * ((A : ℂ) * f) =
      (s.val⁻¹ : ℂ) * ((A : ℂ) *
        ((-Complex.I) * g + ((t / (scaledSide L s).val : ℝ) : ℂ) * f)) := by
  dsimp [scaledSide]
  push_cast
  have hs : (s.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.property.ne'
  have hL : (L.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.property.ne'
  field_simp [hs, hL]

theorem twisted_component_norm (hL2 : L2DilationStatement)
    (N : ℕ) (L s : SFLean.Full.Operators.Length)
    (u : TorusJet N (scaledSide L s)) (v : TorusJet N L)
    (hjet : JetScaling N L s u v) (θ : SFLean.Full.Operators.R3)
    (p : Direction N) :
    ‖(-Complex.I) • gradient v p + ((θ p.2 / L.val : ℝ) : ℂ) • scalar v‖ =
      s.val⁻¹ * ‖(-Complex.I) • gradient u p +
        ((θ p.2 / (scaledSide L s).val : ℝ) : ℂ) • scalar u‖ := by
  let f : Configuration N (scaledSide L s) → ℂ := fun X =>
    (-Complex.I) * gradient u p X +
      ((θ p.2 / (scaledSide L s).val : ℝ) : ℂ) * scalar u X
  have hfM : Measurable f :=
    (measurable_const.mul (Lp.stronglyMeasurable (gradient u p)).measurable).add
      (measurable_const.mul (Lp.stronglyMeasurable (scalar u)).measurable)
  have hf2 : MemLp f 2 (torusLaw N (scaledSide L s)) :=
    ((Lp.memLp (gradient u p)).const_mul (-Complex.I)).add
      ((Lp.memLp (scalar u)).const_mul _)
  obtain ⟨hscaled, hnorm⟩ := hL2 N L s f hfM hf2
  have hcomponent :
      (-Complex.I) • gradient v p + ((θ p.2 / L.val : ℝ) : ℂ) • scalar v =
        (s.val⁻¹ : ℂ) • hscaled.toLp (scaleFunction N L s f) := by
    apply Lp.ext
    filter_upwards [linear_combination_coeFn (torusLaw N L)
        (gradient v p) (scalar v) (-Complex.I) ((θ p.2 / L.val : ℝ) : ℂ),
      Lp.coeFn_smul (s.val⁻¹ : ℂ) (hscaled.toLp (scaleFunction N L s f)),
      MemLp.coeFn_toLp hscaled, hjet.1, hjet.2 p] with X hv hc hf hu hg
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    rw [hv, hc, hf, hu, hg]
    simpa only [scaleFunction, f, Complex.ofReal_div, mul_assoc] using
      twist_scaling_algebra L s (dilationAmplitude N s) (θ p.2)
        (gradient u p (scaleConfig N L s X)) (scalar u (scaleConfig N L s X))
  have hunorm :
      ‖(-Complex.I) • gradient u p +
        ((θ p.2 / (scaledSide L s).val : ℝ) : ℂ) • scalar u‖ =
        (eLpNorm f 2 (torusLaw N (scaledSide L s))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      (linear_combination_coeFn (torusLaw N (scaledSide L s))
        (gradient u p) (scalar u) (-Complex.I)
        ((θ p.2 / (scaledSide L s).val : ℝ) : ℂ))]
  rw [hcomponent, norm_smul, Lp.norm_toLp, hnorm, ← hunorm]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property]

theorem TwistedFormDilationStatement_holds :
    SFLean.Full.Torus.TwistedFormDilationStatement := by
  intro hL2 N L s a _ha u _hu v _hv hjet θ
  unfold twisted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [twisted_component_norm hL2 N L s u v hjet θ p, mul_pow]

end SFLean.Full.W.LTX006

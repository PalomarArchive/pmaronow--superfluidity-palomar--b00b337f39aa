module

public import SFLean.W.ARM16.NormalizationCalculus

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem real_projected_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ g d : α → ℝ} (hφ : MemLp φ 2 μ) (hg : MemLp g 2 μ) (hd : MemLp d 2 μ)
    {r : ℝ} (hr : 0 < r) (hunit : (∫ x, φ x^2 ∂μ) = 1)
    (he : ∀ᵐ x ∂μ, r*d x = g x-φ x*(∫ y, φ y*g y ∂μ)) :
    r^2*(∫ x, d x^2 ∂μ) ≤ ∫ x, g x^2 ∂μ := by
  have hc : ∀ᵐ x ∂μ, (r : ℂ)*(d x : ℂ) = (g x : ℂ)-(φ x : ℂ)*
      (∫ y, (φ y : ℂ)*(g y : ℂ) ∂μ) := by
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    exact he.mono (fun x hx => by exact_mod_cast hx)
  have h := (SFLean.Full.W.NIX040.projected_fiber hφ.ofReal hg.ofReal hd.ofReal hr hunit hc).2
  simpa only [RCLike.norm_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem real_scaled_fiber {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g d : α → ℝ} (hg : MemLp g 2 μ) (hd : MemLp d 2 μ)
    {r : ℝ} (hr : 0 < r) (he : ∀ᵐ x ∂μ, r*d x = g x) :
    r^2*(∫ x, d x^2 ∂μ) = ∫ x, g x^2 ∂μ := by
  have hc : ∀ᵐ x ∂μ, (r : ℂ)*(d x : ℂ) = (g x : ℂ) :=
    he.mono (fun x hx => by exact_mod_cast hx)
  simpa only [RCLike.norm_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    SFLean.Full.W.NIX040.scaled_fiber hg.ofReal hd.ofReal hr hc

def realDirection {j : ℕ} (f : Config j → ℝ) (p : Direction j) (Y : Config j) : ℝ :=
  fderiv ℝ f Y (Pi.single p.1 (Pi.single p.2 1))

theorem realDirection_measurable {j : ℕ} (f : Config j → ℝ) (p : Direction j) :
    Measurable (realDirection f p) :=
  (ContinuousLinearMap.measurable_apply _).comp (measurable_fderiv ℝ f)

theorem normalized_real_fiber_data {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j,
      (∀ᵐ y ∂pointLaw (.torus L), DifferentiableAt ℝ (normalizedFunction L r w) (Fin.cons y X)) ∧
      ∀ p : Direction (j+1), MemLp
        (fun y => realDirection (normalizedFunction L r w) p (Fin.cons y X)) 2
        (pointLaw (.torus L)) := by
  filter_upwards [normalized_ae_differentiable L hr w hw,
    normalized_derivatives_integrable L hr w hw] with X hd hi
  have hrn : ∀ᵐ y ∂pointLaw (.torus L),
      DifferentiableAt ℝ (normalizedFunction L r w) (Fin.cons y X) := by
    filter_upwards [hd] with y hy
    have hh : DifferentiableAt ℝ (fun Z : Config (j+1) =>
        Complex.re (normalizedOrbital (.torus L) r w (Fin.tail Z) (Z 0) : ℂ))
          (Fin.cons y X) := Complex.reCLM.differentiableAt.comp
            (Fin.cons y X : Config (j+1)) hy
    exact hh
  refine ⟨hrn, fun p => ?_⟩
  have hm : AEStronglyMeasurable
      (fun y => realDirection (normalizedFunction L r w) p (Fin.cons y X))
      (pointLaw (.torus L)) := ((realDirection_measurable (normalizedFunction L r w) p).comp
    (continuous_id.finCons continuous_const).measurable).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  apply (hi p).congr
  filter_upwards [hrn] with y hy
  change ‖fderiv ℝ (fun Y : Config (j+1) => (normalizedFunction L r w Y : ℂ))
      (Fin.cons y X) (Pi.single p.1 (Pi.single p.2 1))‖^2 = _
  rw [ofReal_fderiv hy]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem normalization_contraction {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∀ᵐ X ∂configLaw (.torus L) j, 3/4 ≤ fiberMass (.torus L) r w X →
      (∀ p : Direction (j+1), Integrable
        (fun y => realDirection (rawFunction L r w) p (Fin.cons y X)^2)
        (pointLaw (.torus L))) →
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (fun Y =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2 ∂pointLaw (.torus L) ≤
        (4/3)*∑ p : Direction (j+1), ∫ y,
          realDirection (rawFunction L r w) p (Fin.cons y X)^2 ∂pointLaw (.torus L) := by
  filter_upwards [normalized_real_fiber_data L hr w hw, fiberMass_fderiv L hr w hw,
    fiberMass_direction L hr w hw, raw_ae_differentiable L hr w hw] with X hn hm hdir hraw
  intro hmass hri
  let m := fiberMass (.torus L) r w X
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hunit := normalizedOrbital_sq_integral_eq_one (.torus L) r w X hmass
  have hφ : MemLp (normalizedOrbital (.torus L) r w X) 2 (pointLaw (.torus L)) := by
    apply (memLp_two_iff_integrable_sq ?_).2 (normalizedOrbital_sq_integrable _ _ _ hw X)
    exact (((continuous_normalizedOrbital _ _ _ hw).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hb (p : Direction (j+1)) : m*(∫ y,
      realDirection (normalizedFunction L r w) p (Fin.cons y X)^2 ∂pointLaw (.torus L)) ≤
        ∫ y, realDirection (rawFunction L r w) p (Fin.cons y X)^2 ∂pointLaw (.torus L) := by
    have hmem : MemLp (fun y => realDirection (rawFunction L r w) p (Fin.cons y X)) 2
        (pointLaw (.torus L)) := by
      apply (memLp_two_iff_integrable_sq ?_).2 (hri p)
      exact ((realDirection_measurable _ _).comp
        (continuous_id.finCons continuous_const).measurable).aestronglyMeasurable
    rcases p with ⟨i,c⟩
    cases i using Fin.cases with
    | zero =>
      rw [← Real.sq_sqrt hm0.le]
      apply (real_scaled_fiber hmem (hn.2 (0,c)) hs ?_).le
      filter_upwards [hraw] with y hy
      have h := derivative_normalized_raw L r w X y hy hm.2.differentiableAt hmass (0,c)
      have hz : Fin.tail (Pi.single (0 : Fin (j+1)) (Pi.single c 1) : Config (j+1)) = 0 := by
        ext i b
        simp [Fin.tail]
      simpa only [hz, map_zero, mul_zero, sub_zero, realDirection] using h
    | succ i =>
      rw [← Real.sq_sqrt hm0.le]
      apply real_projected_fiber hφ hmem (hn.2 (i.succ,c)) hs hunit
      filter_upwards [hraw] with y hy
      have h := derivative_normalized_raw L r w X y hy hm.2.differentiableAt hmass (i.succ,c)
      have ht : Fin.tail (Pi.single i.succ (Pi.single c 1) : Config (j+1)) =
          Pi.single i (Pi.single c 1) := by ext k b; simp [Fin.tail, Pi.single_apply]
      rw [ht, hdir (i,c)] at h
      have hden : max (Real.sqrt m) (1/2) = Real.sqrt m := by
        apply max_eq_left
        nlinarith [Real.sq_sqrt hm0.le, Real.sqrt_nonneg m]
      have hnorm (z : Point) : normalizedOrbital (.torus L) r w X z =
          rawOrbital (.torus L) r w X z / Real.sqrt m := by
        unfold normalizedOrbital
        change rawOrbital (.torus L) r w X z / max (Real.sqrt m) (1/2) = _
        rw [hden]
      have he : (∫ z, normalizedOrbital (.torus L) r w X z *
          realDirection (rawFunction L r w) (i.succ,c) (Fin.cons z X) ∂pointLaw (.torus L)) =
            (∫ z, rawOrbital (.torus L) r w X z *
              realDirection (rawFunction L r w) (i.succ,c) (Fin.cons z X)
              ∂pointLaw (.torus L))/Real.sqrt m := by
        simp_rw [hnorm, div_mul_eq_mul_div]
        exact integral_div _ _
      rw [he]
      rw [hnorm]
      change Real.sqrt m*realDirection (normalizedFunction L r w) (i.succ,c) (Fin.cons y X) = _
      change Real.sqrt m*realDirection (normalizedFunction L r w) (i.succ,c) (Fin.cons y X) =
        realDirection (rawFunction L r w) (i.succ,c) (Fin.cons y X) -
          rawOrbital (.torus L) r w X y/(2*m)*(2*∫ z, rawOrbital (.torus L) r w X z *
            realDirection (rawFunction L r w) (i.succ,c) (Fin.cons z X)
            ∂pointLaw (.torus L)) at h
      rw [h]
      field_simp
      rw [Real.sq_sqrt hm0.le]
      ring
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have he : (∫ y, ‖derivative (j+1) (fun Y =>
      (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) p (Fin.cons y X)‖^2
        ∂pointLaw (.torus L)) =
      ∫ y, realDirection (normalizedFunction L r w) p (Fin.cons y X)^2 ∂pointLaw (.torus L) := by
    apply integral_congr_ae
    filter_upwards [hn.1] with y hy
    exact congrArg (fun v : ℂ => ‖v‖^2) (ofReal_fderiv hy _) |>.trans (by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl)
  rw [he]
  have hp := hb p
  have hpos : 0 ≤ ∫ y, realDirection (normalizedFunction L r w) p (Fin.cons y X)^2
      ∂pointLaw (.torus L) := integral_nonneg (fun _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hmass hpos
  change (3/4 : ℝ)*_ ≤ m*_ at hmul
  nlinarith

end SFLean.Full.W.ARM16

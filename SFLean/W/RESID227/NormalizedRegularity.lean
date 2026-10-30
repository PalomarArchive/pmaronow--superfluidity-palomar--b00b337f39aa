module

public import SFLean.W.RESID227.RawRegularity

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID227
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM1801

theorem container_restrict_finite {U : Set Point} (hg : geometryValid (.container U)) :
    IsFiniteMeasure (euclideanLaw.restrict U) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr hg.1.2.2.2.2

theorem raw_sq_integral_restrict {U : Set Point} {w : Orbital}
    (hg : geometryValid (.container U)) (hw : orbitalValid (.container U) w)
    {j : ℕ} (r : ℝ) (X : Config j) :
    (∫ y, rawOrbital (.container U) r w X y ^ 2 ∂euclideanLaw.restrict U) =
      fiberMass (.container U) r w X := by
  exact integral_restrict_of_zero_outside hg.1.1.measurableSet
    (fun y hy => by simp [raw_zero_outside hw r X hy])

theorem normalized_sq_integral_restrict {U : Set Point} {w : Orbital}
    (hg : geometryValid (.container U)) (hw : orbitalValid (.container U) w)
    {j : ℕ} (r : ℝ) (X : Config j) :
    (∫ y, normalizedOrbital (.container U) r w X y ^ 2 ∂euclideanLaw.restrict U) =
      ∫ y, normalizedOrbital (.container U) r w X y ^ 2 ∂pointLaw (.container U) := by
  exact integral_restrict_of_zero_outside hg.1.1.measurableSet
    (fun y hy => by simp [normalized_zero_outside hw r X hy])

theorem fiber_mass_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (hg : geometryValid (.container U)) (w : Orbital)
    (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fiberMass (j := j) (.container U) r w) := by
  let := container_restrict_finite hg
  obtain ⟨C, hC⟩ := raw_square_lipschitz hr U w hw j
  let M : ℝ≥0 := ⟨(euclideanLaw.restrict U).real univ, measureReal_nonneg⟩
  refine ⟨C*M, LipschitzWith.of_dist_le_mul fun X Z => ?_⟩
  rw [Real.dist_eq, ← raw_sq_integral_restrict hg hw r X,
    ← raw_sq_integral_restrict hg hw r Z]
  have hi (Z : Config j) : Integrable (fun y => rawOrbital (.container U) r w Z y ^ 2)
      (euclideanLaw.restrict U) :=
    (THW036.rawOrbital_sq_integrable (.container U) r w hw Z).restrict
  rw [← integral_sub (hi X) (hi Z)]
  have hb : ∀ᵐ y ∂euclideanLaw.restrict U,
      ‖rawOrbital (.container U) r w X y ^ 2 - rawOrbital (.container U) r w Z y ^ 2‖ ≤
        (C : ℝ) * dist X Z := by
    apply Eventually.of_forall
    intro y
    have h := hC.dist_le_mul (Fin.cons y X) (Fin.cons y Z)
    simp only [Fin.tail_cons, Fin.cons_zero, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (cons_dist_le X Z y) C.coe_nonneg)
  have h := norm_integral_le_of_norm_le_const hb
  change |∫ y, rawOrbital (.container U) r w X y ^ 2 - rawOrbital (.container U) r w Z y ^ 2
    ∂euclideanLaw.restrict U| ≤ (C : ℝ) * (euclideanLaw.restrict U).real univ * dist X Z
  simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

theorem normalized_multiplier_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (hg : geometryValid (.container U)) (w : Orbital)
    (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (SFLean.Full.Contrib.ARM1801.insertionMultiplier (j := j) (.container U) r w) := by
  obtain ⟨K, hK⟩ := raw_multiplier_lipschitz hr U w hw j
  obtain ⟨C, hC⟩ := fiber_mass_lipschitz hr U hg w hw j
  let m : Config (j+1) → ℝ := fun Y => max (fiberMass (.container U) r w (Fin.tail Y)) (1/4)
  have hm : LipschitzWith C m := by
    simpa only [mul_one, m, Function.comp_def] using
      (hC.comp (tail_lipschitz j)).max_const (1/4)
  obtain ⟨D, hD⟩ := bounded_normalized_lipschitz hK hm
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0)) (by norm_num : (0 : ℝ) < 1/4)
    (fun _ => le_max_right _ _) (fun Y => max_le
      (THW036.fiberMass_le_one (.container U) r w hw (Fin.tail Y)) (by norm_num))
  refine ⟨D, ?_⟩
  convert! hD using 1
  funext Y
  simp only [SFLean.Full.Contrib.ARM1801.insertionMultiplier, normalizedOrbital,
    Complex.ofReal_div, m,
    sqrt_clipped_mass _ (THW036.fiberMass_nonneg (.container U) r w (Fin.tail Y))]

end SFLean.Full.W.RESID227

module

public import SFLean.Full.Thermal.Energy.Kinetic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW044

open SFLean.Full.Thermal.Energy

theorem realLaw_eq : realLaw = (MeasureTheory.volume : Measure ℝ) := rfl

theorem cube_restrict_eq (c : Point) (l : ℝ) :
    euclideanLaw.restrict (cube c l) =
      Measure.pi (fun a => realLaw.restrict (Icc (c a) (c a + l))) := by
  have hc : cube c l = Set.pi univ (fun a => Icc (c a) (c a + l)) := by
    ext x
    simp only [cube, mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, mem_Icc]
  rw [euclideanLaw, hc, realLaw_eq]
  exact Measure.restrict_pi_pi _ _

theorem cube_finite (c : Point) (l : ℝ) :
    IsFiniteMeasure (euclideanLaw.restrict (cube c l)) := by
  rw [cube_restrict_eq, realLaw_eq]
  infer_instance

theorem pointFin_preserving (b : OAI.HardSphere.SphericalCoordinates.Point) (l : ℝ) :
    MeasurePreserving OAI.HardSphere.SphericalCoordinates.pointFin
      ((MeasureTheory.volume : Measure OAI.HardSphere.SphericalCoordinates.Point).restrict
        (OAI.HardSphere.SphericalCoordinates.cube b l))
      (euclideanLaw.restrict
        (cube (OAI.HardSphere.SphericalCoordinates.pointFin b) l)) := by
  rw [cube_restrict_eq, OAI.HardSphere.SphericalCoordinates.cube_volume, realLaw_eq]
  let μ := fun a : Fin 3 =>
    (MeasureTheory.volume : Measure ℝ).restrict
      (Icc (OAI.HardSphere.SphericalCoordinates.pointFin b a)
        (OAI.HardSphere.SphericalCoordinates.pointFin b a + l))
  have hp := (measurePreserving_piFinSuccAbove μ 0).symm
  have hq := (MeasurePreserving.id (μ 0)).prod
    (measurePreserving_piFinTwo (fun a => μ (Fin.succ a))).symm
  convert hp.comp hq using 1
  · funext x a
    fin_cases a <;> rfl
  · rfl

def tuplePoint (c : Point) : OAI.HardSphere.SphericalCoordinates.Point :=
  (c 0, c 1, c 2)

theorem pointFin_tuplePoint (c : Point) :
    OAI.HardSphere.SphericalCoordinates.pointFin (tuplePoint c) = c := by
  funext a
  fin_cases a <;> rfl

theorem configurationFin_preserving (j : ℕ) (c : Point) (l : ℝ) :
    MeasurePreserving (OAI.HardSphere.SphericalCoordinates.configurationFin j)
      (Measure.pi (fun _ : Fin j =>
        (MeasureTheory.volume : Measure OAI.HardSphere.SphericalCoordinates.Point).restrict
          (OAI.HardSphere.SphericalCoordinates.cube (tuplePoint c) l)))
      (cubeLaw j c l) := by
  haveI := cube_finite (OAI.HardSphere.SphericalCoordinates.pointFin (tuplePoint c)) l
  have hp := measurePreserving_pi _ _ (fun _ : Fin j => pointFin_preserving (tuplePoint c) l)
  convert hp using 1
  · rfl
  · simp only [pointFin_tuplePoint, cubeLaw]

theorem cubeLaw_finite (j : ℕ) (c : Point) (l : ℝ) : IsFiniteMeasure (cubeLaw j c l) := by
  haveI := cube_finite c l
  unfold cubeLaw
  infer_instance

theorem derivative_continuous {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (p : Direction j) : Continuous (derivative j f p) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem smooth_cube_bound {j : ℕ} {c : Point} {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) {f : Config j → ℂ} (hF : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (cubeLaw j c l))
    (hd : ∀ p, MemLp (derivative j f p) 2 (cubeLaw j c l))
    (hz : ∀ X i k, i ≠ k → distance (.container univ) (X i) (X k) ≤ a → f X = 0) :
    cubeConstant * a / l ^ 3 * (j : ℝ) * ((j : ℝ) - 1) * ‖hf.toLp f‖ ^ 2 ≤
      ∑ p : Direction j, ‖(hd p).toLp (derivative j f p)‖ ^ 2 := by
  let T := OAI.HardSphere.SphericalCoordinates.configurationFin j
  have hp := configurationFin_preserving j c l
  have hz' : ∀ X i k, i ≠ k →
      OAI.HardSphere.SphericalCoordinates.sqRadius (X i - X k) ≤ a ^ 2 →
      (f ∘ T) X = 0 := by
    intro X i k hik hdist
    apply hz (T X) i k hik
    apply Real.sqrt_le_iff.mpr
    refine ⟨ha.le, ?_⟩
    simpa only [distance, T, OAI.HardSphere.SphericalCoordinates.configurationFin_apply,
      OAI.HardSphere.SphericalCoordinates.sqRadius_eq_sum, map_sub, Pi.sub_apply] using hdist
  have h := OAI.HardSphere.SphericalCoordinates.smooth_cube_energy
    (hF.comp T.contDiff) ha hl (tuplePoint c) hz'
  have hgrad (X : Fin j → OAI.HardSphere.SphericalCoordinates.Point) (i : Fin j) :
      OAI.HardSphere.SphericalCoordinates.particleGradSq (f ∘ T) i X =
        ∑ q : Fin 3, ‖derivative j f (i, q) (T X)‖ ^ 2 := by
    have hcomp := (hF.differentiable (by norm_num) (T X)).hasFDerivAt.comp X T.hasFDerivAt
    have hd' (q : Fin 3) :
        fderiv ℝ (f ∘ T) X (Pi.single i
          (![OAI.HardSphere.SphericalCoordinates.axis0,
            OAI.HardSphere.SphericalCoordinates.axis1,
            OAI.HardSphere.SphericalCoordinates.axis2] q)) =
          derivative j f (i, q) (T X) := by
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, T,
        OAI.HardSphere.SphericalCoordinates.configurationFin_single, derivative]
    have h0 := hd' 0
    have h1 := hd' 1
    have h2 := hd' 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] at h0 h1 h2
    simp only [OAI.HardSphere.SphericalCoordinates.particleGradSq, h0, h1, h2,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  have hn := hp.lintegral_comp (hF.continuous.norm.pow 2).measurable.ennreal_ofReal
  simp only [Pi.pow_apply] at hn
  change (∫⁻ X, ENNReal.ofReal (‖(f ∘ T) X‖ ^ 2) ∂_) = _ at hn
  rw [hn, ← OAI.HardSphere.smooth_norm_lintegral hf] at h
  have hg (i : Fin j) :
      (∫⁻ X, ENNReal.ofReal
        (OAI.HardSphere.SphericalCoordinates.particleGradSq (f ∘ T) i X)
        ∂Measure.pi (fun _ : Fin j =>
          (MeasureTheory.volume : Measure OAI.HardSphere.SphericalCoordinates.Point).restrict
            (OAI.HardSphere.SphericalCoordinates.cube (tuplePoint c) l))) =
      ∑ q : Fin 3, ENNReal.ofReal (‖(hd (i, q)).toLp (derivative j f (i, q))‖ ^ 2) := by
    simp_rw [hgrad, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_finsetSum _ (fun q _ => by
      simpa only [Pi.pow_apply, Function.comp_apply] using
        (((derivative_continuous hF (i, q)).comp T.continuous).norm.pow 2).measurable.ennreal_ofReal)]
    apply Finset.sum_congr rfl
    intro q _
    have hq := hp.lintegral_comp
      ((derivative_continuous hF (i, q)).norm.pow 2).measurable.ennreal_ofReal
    simp only [Pi.pow_apply] at hq
    rw [hq, ← OAI.HardSphere.smooth_norm_lintegral (hd (i, q))]
  simp_rw [hg] at h
  have hc := OAI.HardSphere.cube_energy_coefficient_nonneg j ha.le hl.le
  rw [← ENNReal.ofReal_mul hc] at h
  have he : (∑ i : Fin j, ∑ q : Fin 3,
      ENNReal.ofReal (‖(hd (i, q)).toLp (derivative j f (i, q))‖ ^ 2)) =
      ENNReal.ofReal (∑ p : Direction j, ‖(hd p).toLp (derivative j f p)‖ ^ 2) := by
    rw [Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply Finset.sum_congr rfl
    intro i _
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
  rw [he] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end SFLean.Full.W.THW044

module

public import SFLean.W.MGX049.Weights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX049
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem average_memLp (p : Problem) (F : Noise p × State p → ℂ)
    (hm : Measurable F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    MemLp (fun X => ∫ w, F (w, X) ∂coordinateWiener p.N) 2
      (Operators.torusLaw p.N p.M) := by
  letI := coordinate_probability p.N
  letI := torus_finite p
  apply MemLp.of_bound hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable C
  apply ae_of_all
  intro X
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := coordinateWiener p.N)
      (ae_of_all _ (fun w => hC (w, X)))

theorem freeAverage_memLp (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    {f : State p → ℂ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ X, ‖f X‖ ≤ B) :
    MemLp (freeAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  have he : freeAverage p t f = fun X =>
      ∫ w, freeWeight p t (w, X) * f (trajectory p t w X Paths.oneTime)
        ∂coordinateWiener p.N := funext (freeAverage_eq p t f)
  rw [he]
  apply average_memLp p _
    ((freeWeight_measurable p hp t).mul
      (hf.comp ((trajectory_continuous p t).eval continuous_const).measurable))
      (C := Real.exp (p.bound*t) * B)
  intro z
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul]
  exact mul_le_mul (freeWeight_bound p hp ht z) (hfB _)
    (norm_nonneg _) (Real.exp_pos _).le

theorem killedLiftAverage_memLp (p : Problem) (hp : Valid p) {t : ℝ} (ht : 0 ≤ t)
    {f : State p → ℂ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ X, ‖f X‖ ≤ B) :
    MemLp (killedLiftAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  apply average_memLp p _
    ((killedWeight_measurable p hp t).mul
      (hf.comp ((trajectory_continuous p t).eval continuous_const).measurable))
      (C := Real.exp (p.bound*t) * B)
  intro z
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul]
  exact mul_le_mul (killedWeight_bound p hp ht z) (hfB _)
    (norm_nonneg _) (Real.exp_pos _).le

theorem toL2_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ)
    (hf : MemLp f 2 μ) : toL2 μ f = hf.toLp f := by
  simp only [toL2, dif_pos hf]

theorem toL2_coe {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ)
    (hf : MemLp f 2 μ) : (toL2 μ f : X → ℂ) =ᵐ[μ] f := by
  rw [toL2_eq μ f hf]
  exact hf.coeFn_toLp

theorem trajectory_marginal (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun z : Noise p × State p => trajectory p t z.1 z.2 s)
      ((coordinateWiener p.N).prod (Operators.torusLaw p.N p.M))
      (Operators.torusLaw p.N p.M) := by
  rw [coordinateLaw_eq, torusLaw_eq]
  exact OAI.HardSphere.freeTrajectory_marginal p.N p.M t s

theorem transition_eq_killedLiftAverage (p : Problem) (hp : Valid p)
    {t : ℝ} (ht : 0 ≤ t) (A : Hilbert p →L[ℂ] Hilbert p)
    (hA : HasPathPairing p t A) {f : State p → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ X, ‖f X‖ ≤ B) :
    A (toL2 (Operators.torusLaw p.N p.M) f) =
      toL2 (Operators.torusLaw p.N p.M) (killedLiftAverage p t f) := by
  letI := coordinate_probability p.N
  letI := torus_finite p
  have hfLp : MemLp f 2 (Operators.torusLaw p.N p.M) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hfB)
  have hkLp := killedLiftAverage_memLp p hp ht hf hB hfB
  apply ext_inner_left ℂ
  intro u
  have hi : Integrable (fun z : Noise p × State p =>
      star (u z.2) * killedWeight p t z * f (trajectory p t z.1 z.2 Paths.oneTime))
      ((coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)) := by
    apply ((((Lp.memLp u).integrable (by norm_num)).norm.comp_snd
      (coordinateWiener p.N)).mul_const (Real.exp (p.bound*t) * B)).mono'
    · have hfe : StronglyMeasurable (fun z : Noise p × State p =>
          f (trajectory p t z.1 z.2 Paths.oneTime)) :=
        (hf.comp ((trajectory_continuous p t).eval continuous_const).measurable).stronglyMeasurable
      exact ((((Lp.stronglyMeasurable u).comp_measurable measurable_snd).star.mul
        (killedWeight_measurable p hp t).stronglyMeasurable).mul hfe).aestronglyMeasurable
    · apply ae_of_all
      intro z
      simp only [norm_mul, norm_star]
      calc
        ‖u z.2‖ * ‖killedWeight p t z‖ * ‖f (trajectory p t z.1 z.2 Paths.oneTime)‖
            ≤ ‖u z.2‖ * (Real.exp (p.bound*t) * B) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (killedWeight_bound p hp ht z) (hfB _)
                  (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
        _ = _ := rfl
  have he : (fun z : Noise p × State p => pathPairing p t u
      (toL2 (Operators.torusLaw p.N p.M) f) (trajectory p t z.1 z.2))
      =ᵐ[(coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)]
      (fun z => star (u z.2) * killedWeight p t z *
        f (trajectory p t z.1 z.2 Paths.oneTime)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (trajectory_start p t),
      Measure.quasiMeasurePreserving_fst.ae (weight_trajectory p hp t),
      (trajectory_marginal p t Paths.oneTime).quasiMeasurePreserving.ae
        (toL2_coe _ f hfLp)] with z hz hw hfz
    simp only [pathPairing, hz z.2, hw z.2, hfz]
  rw [(hA u (toL2 (Operators.torusLaw p.N p.M) f)).2]
  rw [freeLaw, integral_map (trajectory_continuous p t).measurable.aemeasurable
    (hA u (toL2 (Operators.torusLaw p.N p.M) f)).1.aestronglyMeasurable,
    integral_congr_ae he, integral_prod_symm _ hi]
  simp_rw [mul_assoc, integral_const_mul]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toL2_coe _ (killedLiftAverage p t f) hkLp] with X hX
  rw [RCLike.inner_apply, hX, mul_comm]
  rfl

end SFLean.Full.W.MGX049

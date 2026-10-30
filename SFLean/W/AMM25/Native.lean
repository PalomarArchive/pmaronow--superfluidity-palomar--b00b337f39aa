module

public import SFLean.Full.Contrib.AMM25.Loop
public import SFLean.W.AMM.Field
public import SFLean.W.F2SAN006.Kernels
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25

theorem time_integrable {J : ℕ} {W : R3 → ℝ} (hW : Measurable W)
    (hbound : ∀ y, 0 ≤ W y ∧ W y ≤ 1) (x : Path J) :
    Integrable (fun u : ℝ => ∑ i : Fin J, W (x (clampTime u) i)) timeLaw := by
  let : IsProbabilityMeasure timeLaw := AMM.timeLaw_probability
  apply Integrable.of_bound (by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    apply hW.comp
    have hc : Continuous clampTime := by unfold clampTime; fun_prop
    exact ((continuous_apply i).comp (x.continuous.comp hc)).measurable) J
  filter_upwards [] with u
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hbound _).1)]
  calc
    _ ≤ ∑ _i : Fin J, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hbound _).2
    _ = J := by simp

theorem timePotential_eq {J : ℕ} {g : Geometry} {W : R3 → ℝ}
    (hW : boundedField g W) (x : Path J) :
    timePotential W x = ∫ u : ℝ, ∑ i : Fin J, W (x (clampTime u) i) ∂timeLaw := by
  exact dite_eq_left (time_integrable hW.1 hW.2.1 x)

theorem timePotential_smul {J : ℕ} {g : Geometry} {W : R3 → ℝ}
    (hW : boundedField g W) (v : ℝ) (x : Path J) :
    timePotential (fun y => v * W y) x = v * timePotential W x := by
  have hi := (time_integrable hW.1 hW.2.1 x).const_mul v
  simp_rw [Finset.mul_sum] at hi
  unfold timePotential
  rw [ite_eq_left hi, ite_eq_left (time_integrable hW.1 hW.2.1 x)]
  simp only [← Finset.mul_sum, integral_const_mul]

theorem measurable_timePotential {J : ℕ} {g : Geometry} {W : R3 → ℝ}
    (hW : boundedField g W) : Measurable (timePotential (N := J) W) := by
  let : IsProbabilityMeasure timeLaw := AMM.timeLaw_probability
  have hm : Measurable (fun p : Path J × ℝ =>
      ∑ i : Fin J, W (p.1 (clampTime p.2) i)) := by
    apply Finset.measurable_sum
    intro i _
    apply hW.1.comp
    have hc : Continuous (fun p : Path J × ℝ => p.1 (clampTime p.2) i) := by
      unfold clampTime
      fun_prop
    exact hc.measurable
  have he : timePotential (N := J) W =
      fun x => ∫ u : ℝ, ∑ i : Fin J, W (x (clampTime u) i) ∂timeLaw := by
    funext x
    exact timePotential_eq hW x
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_loop_bridge (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) (π : Equiv.Perm (Fin J)) :
    Measurable (fun X : Start J =>
      (freeBridge q.geometry J (beta q) X (fun i => X (π i))).restrict
        (survival q.geometry J (radius q))) := by
  have hp : Measurable (fun X : Start J => (X, fun i => X (π i))) :=
    measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))
  have hb : Measurable (fun X : Start J =>
      freeBridge q.geometry J (beta q) X (fun i => X (π i))) :=
    (F2SAN006.measurable_freeBridge q.geometry J (beta q)).comp
      (f := fun X : Start J => (X, fun i => X (π i))) hp
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [Measure.restrict_apply hS]
  exact (Measure.measurable_coe
      (hS.inter (F2SAN006.survival_open _ _ _ hg).measurableSet)).comp
    (f := fun X : Start J => freeBridge q.geometry J (beta q) X (fun i => X (π i))) hb

theorem lintegral_loop (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) (f : Path J → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂loopMeasure q J) = (J.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ X, ∑ π : Equiv.Perm (Fin J), ∫⁻ x in survival q.geometry J (radius q),
        f x ∂freeBridge q.geometry J (beta q) X (fun i => X (π i))
      ∂positionLaw q.geometry J := by
  rw [loopMeasure, lintegral_smul_measure, lintegral_sum_measure, tsum_fintype]
  simp_rw [Measure.lintegral_bind (measurable_loop_bridge q J hg _).aemeasurable
    hf.aemeasurable]
  rw [lintegral_finsetSum]
  · rfl
  · intro π _
    exact (Measure.measurable_lintegral hf).comp
      (measurable_loop_bridge q J hg π)

theorem loop_laplace (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) (v : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (beta q * v * timePotential W x))
      ∂loopMeasure q J) = fieldPartition q J (fun y => v * W y) := by
  rw [lintegral_loop q J hg _
    (((measurable_timePotential hW).const_mul (beta q * v)).exp.ennreal_ofReal)]
  simp only [fieldPartition, fieldKernel, timePotential_smul hW v, mul_assoc]

theorem loop_mass (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) :
    loopMeasure q J univ = fieldPartition q J (fun _ => 0) := by
  have hW : boundedField q.geometry (fun _ => 0) := by
    refine ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    cases q.geometry <;> simp
  simpa using loop_laplace q J hg hW 0

def diagonalWeight (q : Parameters) (J : ℕ) (W : R3 → ℝ) (X : Start J) : ℝ≥0∞ :=
  (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    fieldKernel q.geometry J (radius q) (beta q) W X (fun i => X (π i))

theorem diagonalWeight_integral (q : Parameters) (J : ℕ) (W : R3 → ℝ) :
    (∫⁻ X, diagonalWeight q J W X ∂positionLaw q.geometry J) = fieldPartition q J W := by
  simp only [diagonalWeight, fieldPartition]
  exact lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])

theorem fieldEquilibrium_diagonal (q : Parameters) (J : ℕ) (W : R3 → ℝ) :
    fieldEquilibrium q J W = (positionLaw q.geometry J).withDensity
      (fun X => (fieldPartition q J W)⁻¹ * diagonalWeight q J W X) := by
  simp only [fieldEquilibrium, diagonalWeight, mul_assoc]

theorem measurable_diagonalWeight (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) (v : ℝ) :
    Measurable (diagonalWeight q J (fun y => v * W y)) := by
  unfold diagonalWeight
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have he : (fun X : Start J =>
      fieldKernel q.geometry J (radius q) (beta q) (fun y => v * W y)
        X (fun i => X (π i))) =
      (fun X : Start J => ∫⁻ x in survival q.geometry J (radius q),
        ENNReal.ofReal (Real.exp (beta q * v * timePotential W x))
          ∂freeBridge q.geometry J (beta q) X (fun i => X (π i))) := by
    simp only [fieldKernel, timePotential_smul hW v, mul_assoc]
  rw [he]
  exact (Measure.measurable_lintegral
    (((measurable_timePotential hW).const_mul (beta q * v)).exp.ennreal_ofReal)).comp
      (f := fun X : Start J =>
        (freeBridge q.geometry J (beta q) X (fun i => X (π i))).restrict
          (survival q.geometry J (radius q))) (measurable_loop_bridge q J hg π)

theorem boundedField_smul {g : Geometry} {W : R3 → ℝ} (hW : boundedField g W)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : boundedField g (fun y => u * W y) := by
  refine ⟨hW.1.const_mul u, fun y => ⟨mul_nonneg hu.1 (hW.2.1 y).1, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hW.2.1 y).2 hu.1).trans (by simpa using hu.2)
  · cases g with
    | torus L => intro y v; exact congrArg (fun r : ℝ => u * r) (hW.2.2 y v)
    | container U => trivial

theorem fieldPartition_vacuum (q : Parameters) (W : R3 → ℝ) :
    fieldPartition q 0 W = fieldPartition q 0 (fun _ => 0) := by
  simp only [fieldPartition, fieldKernel, timePotential, Fin.sum_univ_zero,
    integral_zero]

end SFLean.Full.W.AMM25

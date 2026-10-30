module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.W.F2SAN006.Kernels
public import SFLean.W.MGX066.TimeIntegral
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem timeLaw_eq_real : timeLaw =
    SFLean.Full.Operators.realLebesgue.restrict (Icc 0 1) := by
  have hp : parallelepiped (Module.Basis.singleton Unit ℝ) = Icc (0 : ℝ) 1 := by
    rw [parallelepiped_basis_eq]
    ext x
    simp
  have h : (Module.Basis.singleton Unit ℝ).addHaar =
      SFLean.Full.Operators.realLebesgue := by
    rw [SFLean.Full.W.OPW001.realLebesgue_eq, Module.Basis.addHaar_eq_iff]
    change (MeasureSpace.volume : Measure ℝ)
      (parallelepiped (Module.Basis.singleton Unit ℝ)) = 1
    rw [hp]
    simp
  exact congrArg (fun μ : Measure ℝ => μ.restrict (Icc 0 1)) h

theorem timeLaw_finite : IsFiniteMeasure timeLaw := by
  rw [timeLaw_eq_real, SFLean.Full.W.OPW001.realLebesgue_eq]
  infer_instance

theorem field_sum_measurable {N : ℕ} (W : R3 → ℝ) (hW : Measurable W) :
    Measurable (fun p : Path N × ℝ => ∑ i, W (p.1 (clampTime p.2) i)) := by
  apply Finset.measurable_sum
  intro i _
  apply hW.comp
  apply Continuous.measurable
  unfold clampTime
  fun_prop

theorem field_sum_bound {N : ℕ} (W : R3 → ℝ)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X : Start N) :
    ‖∑ i, W (X i)‖ ≤ (N : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hW _).1)]
  calc
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hW _).2
    _ = N := by simp

theorem field_time_integrable {N : ℕ} (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (x : Path N) :
    Integrable (fun u : ℝ => ∑ i, W (x (clampTime u) i)) timeLaw := by
  let := timeLaw_finite
  exact Integrable.of_bound ((field_sum_measurable W hm).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    N (Filter.Eventually.of_forall fun _ => field_sum_bound W hW _)

theorem timePotential_eq {N : ℕ} (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (x : Path N) :
    timePotential W x = ∫ u, ∑ i, W (x u i) ∂SFLean.Full.Magnetic.timeLaw := by
  rw [timePotential, ite_eq_left (field_time_integrable W hm hW x),
    SFLean.Full.Magnetic.timeLaw,
    integral_map SFLean.Full.W.MGX066.continuous_clampTime.measurable.aemeasurable]
  · rw [timeLaw_eq_real]
    rfl
  · exact (Finset.measurable_sum _ fun i _ => hm.comp (by fun_prop)).aestronglyMeasurable

theorem measurable_timePotential {N : ℕ} (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (timePotential W : Path N → ℝ) := by
  let := timeLaw_finite
  have he : (timePotential W : Path N → ℝ) =
      fun x => ∫ u, ∑ i, W (x (clampTime u) i) ∂timeLaw := by
    funext x
    exact dite_eq_left (field_time_integrable W hm hW x)
  rw [he]
  exact (field_sum_measurable W hm).stronglyMeasurable.integral_prod_right'.measurable

theorem timePotential_split {N : ℕ} (W : R3 → ℝ)
    (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (s t : Duration) (x : Path N) :
    (s.val+t.val) * timePotential W x =
      s.val * timePotential W (splitEuclidean N s t x).2.1 +
      t.val * timePotential W (splitEuclidean N s t x).2.2 := by
  simp_rw [timePotential_eq W hm hW]
  exact SFLean.Full.W.MGX066.time_integral_split s t
    (fun u => ∑ i, W (x u i))
    (Finset.measurable_sum _ fun i _ => hm.comp (by fun_prop)) N
    (fun _ => field_sum_bound W hW _)

def bridgeWeight (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (x : Path N) : ℝ≥0∞ :=
  (survival (.torus L) N r).indicator
    (fun x => ENNReal.ofReal (Real.exp (u.val * timePotential W x))) x

theorem measurable_bridgeWeight (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (bridgeWeight N L r u W) := by
  exact ((measurable_const.mul (measurable_timePotential W hm hW)).exp.ennreal_ofReal).indicator
    (SFLean.Full.W.F2SAN006.survival_open (.torus L) N r isOpen_univ).measurableSet

theorem bridgeWeight_split (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (x : Path N) :
    bridgeWeight N L r (addDuration s t) W x =
      bridgeWeight N L r s W (splitEuclidean N s t x).2.1 *
      bridgeWeight N L r t W (splitEuclidean N s t x).2.2 := by
  have hs : x ∈ survival (.torus L) N r ↔
      (splitEuclidean N s t x).2.1 ∈ survival (.torus L) N r ∧
      (splitEuclidean N s t x).2.2 ∈ survival (.torus L) N r := by
    simp_rw [SFLean.Full.W.F2SAN006.survival_torus]
    exact SFLean.Full.W.PATH012.split_survives_iff N L r s t x
  by_cases hx : x ∈ survival (.torus L) N r
  · obtain ⟨h₁,h₂⟩ := hs.mp hx
    simp only [bridgeWeight, indicator_of_mem hx, indicator_of_mem h₁, indicator_of_mem h₂,
      addDuration]
    rw [timePotential_split W hm hW, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rcases not_and_or.mp (mt hs.mpr hx) with h₁ | h₂
    · simp [bridgeWeight, indicator_of_notMem hx, indicator_of_notMem h₁]
    · simp [bridgeWeight, indicator_of_notMem hx, indicator_of_notMem h₂]

end SFLean.Full.W.AFD09

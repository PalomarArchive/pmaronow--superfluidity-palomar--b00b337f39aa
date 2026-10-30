module

public import SFLean.W.UFK04.EuclideanZeroSymmetry
public import SFLean.W.HFKA03.Kernels
public import OAI.Analysis.HardSphere.Bridges.BridgeResidual

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK26S

open Contrib.BHYP UFK04

theorem scalar_bridge_gaussian_tail :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      OAI.HardSphere.Wiener.bridgeLaw.real {b | R ≤ ‖b‖} ≤
        C * Real.exp (-c * R^2) := by
  let μ := OAI.HardSphere.Wiener.bridgeLaw
  obtain ⟨c, hc, hi⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq μ
  let M := ∫⁻ b : C(Defs.Paths.Time, ℝ),
    ENNReal.ofReal (Real.exp (c * ‖b‖^2)) ∂μ
  have hM : M ≠ ⊤ := by
    dsimp [M]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_ne_top
  refine ⟨c, M.toReal, hc, ENNReal.toReal_nonneg, ?_⟩
  intro R hR
  have hsub : {b : C(Defs.Paths.Time, ℝ) | R ≤ ‖b‖} ⊆
      {b | ENNReal.ofReal (Real.exp (c * R^2)) ≤
        ENNReal.ofReal (Real.exp (c * ‖b‖^2))} := by
    intro b hb
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hb 2) hc.le))
  have hm : Measurable (fun b : C(Defs.Paths.Time, ℝ) =>
      ENNReal.ofReal (Real.exp (c * ‖b‖^2))) := by fun_prop
  have htail := (measure_mono hsub).trans
    (meas_ge_le_lintegral_div (μ := μ) hm.aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (c * R^2))))
      ENNReal.ofReal_ne_top)
  have heq : M / ENNReal.ofReal (Real.exp (c * R^2)) =
      M * ENNReal.ofReal (Real.exp (-c * R^2)) := by
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 3
    ring
  rw [heq] at htail
  have hfin : M * ENNReal.ofReal (Real.exp (-c * R^2)) ≠ ⊤ :=
    ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin htail
  simpa only [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

theorem coordinate_bridge_gaussian_tail (ι : Type) [Fintype ι] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      (bridgeCoordinateLaw ι).real {b | ∃ i, R ≤ ‖b i‖} ≤
        C * Real.exp (-c * R^2) := by
  obtain ⟨c, C, hc, hC, htail⟩ := scalar_bridge_gaussian_tail
  let : IsProbabilityMeasure (bridgeCoordinateLaw ι) := by
    unfold bridgeCoordinateLaw
    infer_instance
  refine ⟨c, Fintype.card ι * C, hc, by positivity, ?_⟩
  intro R hR
  have he : {b : BridgeCoordinates ι | ∃ i, R ≤ ‖b i‖} =
      ⋃ i : ι, {b | R ≤ ‖b i‖} := by ext b; simp
  rw [he]
  calc
    _ ≤ ∑ i : ι, (bridgeCoordinateLaw ι).real {b | R ≤ ‖b i‖} :=
      measureReal_iUnion_fintype_le _
    _ = ∑ _i : ι, OAI.HardSphere.Wiener.bridgeLaw.real {b | R ≤ ‖b‖} := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg ENNReal.toReal
        ((measurePreserving_eval
          (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw) i).measure_preimage
          (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
    _ ≤ ∑ _i : ι, C * Real.exp (-c * R^2) := Finset.sum_le_sum (fun _ _ => htail R hR)
    _ = _ := by simp [mul_assoc]

def dimensionSize (ι : Type) [Fintype ι] : ℝ := Fintype.card ι + 1

theorem dimensionSize_pos (ι : Type) [Fintype ι] : 0 < dimensionSize ι := by
  unfold dimensionSize
  positivity

theorem euclidean_norm_le_sum {ι : Type} [Fintype ι] (x : Euclidean ι) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  calc
    _ = ‖∑ i, (EuclideanSpace.basisFun ι ℝ).repr x i •
        EuclideanSpace.basisFun ι ℝ i‖ := by rw [(EuclideanSpace.basisFun ι ℝ).sum_repr]
    _ ≤ ∑ i, ‖(EuclideanSpace.basisFun ι ℝ).repr x i •
        EuclideanSpace.basisFun ι ℝ i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul]

theorem bridge_vector_bound {ι : Type} [Fintype ι]
    (b : BridgeCoordinates ι) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ i, ‖b i‖ ≤ R)
    (s : Defs.Paths.Time) :
    ‖WithLp.toLp 2 (fun i => b i s)‖ ≤ dimensionSize ι * R := by
  calc
    _ ≤ ∑ i, ‖b i s‖ := euclidean_norm_le_sum _
    _ ≤ ∑ _i : ι, R := Finset.sum_le_sum (fun i _ =>
      ((b i).norm_coe_le_norm s).trans (hb i))
    _ ≤ dimensionSize ι * R := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dimensionSize]
      nlinarith

theorem affineBridge_dist_le {ι : Type} [Fintype ι]
    (t : Defs.Paths.Duration) (x y : Euclidean ι) (b : BridgeCoordinates ι)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ i, ‖b i‖ ≤ R) (s : Defs.Paths.Time) :
    dist (affineBridgePath t x y b s) y ≤
      ‖x - y‖ + Real.sqrt (2 * t.val) * (dimensionSize ι * R) := by
  have he : affineBridgePath t x y b s - y =
      (1 - s.val) • (x - y) +
        Real.sqrt (2 * t.val) • WithLp.toLp 2 (fun i => b i s) := by
    ext i
    change x i + s.val * (y i - x i) + Real.sqrt (2 * t.val) * b i s - y i =
      (1 - s.val) * (x i - y i) + Real.sqrt (2 * t.val) * b i s
    ring
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖(1 - s.val) • (x - y)‖ +
        ‖Real.sqrt (2 * t.val) • WithLp.toLp 2 (fun i => b i s)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + Real.sqrt (2 * t.val) * (dimensionSize ι * R) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr s.property.2),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.property.1]))
        (mul_le_mul_of_nonneg_left (bridge_vector_bound b hR hb s) (Real.sqrt_nonneg _))

end SFLean.Full.W.UFK26S

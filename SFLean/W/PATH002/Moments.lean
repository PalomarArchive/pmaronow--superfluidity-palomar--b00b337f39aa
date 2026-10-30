module

public import SFLean.Full.Defs.Paths.AreaNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Probability.Moments.Variance

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH002
open SFLean.Full.Defs.Paths

lemma cross3_sq_le (v w : R3) : ‖cross3 v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have heq : ‖cross3 v w‖ ^ 2 + (∑ i : Fin 3, v i * w i) ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, cross3, cross_apply, Fin.sum_univ_succ]
    ring
  nlinarith [sq_nonneg (∑ i : Fin 3, v i * w i)]

lemma centered_sq_sum_pi {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → E i → ℝ) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (hz : ∀ i, (∫ x, f i x ∂μ i) = 0) :
    (∫ z, (∑ i, f i (z i)) ^ 2 ∂Measure.pi μ) =
      ∑ i, ∫ z, (f i z) ^ 2 ∂μ i := by
  have hp (i : ι) : MemLp (fun z => f i (z i)) 2 (Measure.pi μ) :=
    (hf i).comp_measurePreserving (measurePreserving_eval μ i)
  have hs : MemLp (fun z => ∑ i, f i (z i)) 2 (Measure.pi μ) :=
    memLp_finsetSum _ (fun i _ => hp i)
  have hmean : (∫ z, (∑ i, f i (z i)) ∂Measure.pi μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hp i).integrable (by norm_num))]
    simp_rw [integral_comp_eval (hf _).aestronglyMeasurable, hz]
    simp
  have hv : variance (fun z => ∑ i, f i (z i)) (Measure.pi μ) =
      ∑ i, ProbabilityTheory.variance (f i) (μ i) := by
    simpa only [Finset.sum_fn] using variance_sum_pi hf
  rw [variance_eq_integral hs.aemeasurable, hmean] at hv
  simp only [sub_zero] at hv
  convert hv using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_eq_integral (hf i).aemeasurable, hz i]
  simp

lemma centered_norm_sq_sum_pi {ι : Type*} [Fintype ι]
    (μ : ι → Measure R3) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → R3 → R3) (hf : ∀ i, MemLp (f i) 2 (μ i))
    (hz : ∀ i c, (∫ x, f i x c ∂μ i) = 0) :
    (∫ z, ‖∑ i, f i (z i)‖ ^ 2 ∂Measure.pi μ) =
      ∑ i, ∫ z, ‖f i z‖ ^ 2 ∂μ i := by
  have hp (i : ι) : MemLp (fun z => f i (z i)) 2 (Measure.pi μ) :=
    (hf i).comp_measurePreserving (measurePreserving_eval μ i)
  have hs : MemLp (fun z => ∑ i, f i (z i)) 2 (Measure.pi μ) :=
    memLp_finsetSum _ (fun i _ => hp i)
  have happ (z : ι → R3) (c : Fin 3) : (∑ i, f i (z i)) c = ∑ i, f i (z i) c :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) c) _ _
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun c _ => (hs.eval_piLp c).integrable_sq)]
  simp_rw [happ, centered_sq_sum_pi μ _ (fun i => (hf i).eval_piLp _) (fun i => hz i _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun c _ => ((hf i).eval_piLp c).integrable_sq)]

lemma gaussian_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : NNReal}
    (h : HasLaw X (gaussianReal 0 v) μ) : (∫ z, X z ^ 2 ∂μ) = v := by
  have hv := h.variance_eq
  rw [variance_eq_integral h.aemeasurable, h.integral_eq, integral_id_gaussianReal] at hv
  simpa using hv

def crossRight (d : R3) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => cross3 v d
      map_add' := by
        intro a b
        ext c
        fin_cases c <;> simp [cross3, cross_apply, sub_add_sub_comm]
      map_smul' := by
        intro r a
        ext c
        fin_cases c <;> simp [cross3, cross_apply] }

def vectorGaussian (v : NNReal) : Measure R3 :=
  (Measure.pi (fun _ : Fin 3 => gaussianReal 0 v)).map (WithLp.toLp 2)

lemma vectorGaussian_probability (v : NNReal) : IsProbabilityMeasure (vectorGaussian v) := by
  unfold vectorGaussian
  infer_instance

lemma vectorGaussian_coord (v : NNReal) (c : Fin 3) :
    HasLaw (fun z : R3 => z c) (gaussianReal 0 v) (vectorGaussian v) := by
  refine ⟨by fun_prop, ?_⟩
  unfold vectorGaussian
  rw [Measure.map_map (by fun_prop) (WithLp.measurable_toLp _ _)]
  exact (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 v) c).map_eq

lemma vectorGaussian_memLp (v : NNReal) : MemLp id 2 (vectorGaussian v) := by
  apply MemLp.of_eval_piLp
  intro c
  exact (vectorGaussian_coord v c).memLp (memLp_id_gaussianReal 2)

lemma vectorGaussian_mean (v : NNReal) : (∫ z, z ∂vectorGaussian v) = 0 := by
  let := vectorGaussian_probability v
  ext c
  change (∫ z, id z ∂vectorGaussian v) c = 0
  rw [eval_integral_piLp (fun i => ((vectorGaussian_memLp v).eval_piLp i).integrable
    (by norm_num)) c]
  simpa using (vectorGaussian_coord v c).integral_eq

lemma vectorGaussian_sq (v : NNReal) :
    (∫ z, ‖z‖ ^ 2 ∂vectorGaussian v) = 3 * (v : ℝ) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum (f := fun (c : Fin 3) (z : R3) => z c ^ 2)
    _ (fun c _ => ((vectorGaussian_memLp v).eval_piLp c).integrable_sq)]
  simp [gaussian_sq_integral (vectorGaussian_coord v _)]

lemma vectorGaussian_cross_mean (v : NNReal) (d : R3) :
    (∫ z, cross3 z d ∂vectorGaussian v) = 0 := by
  let := vectorGaussian_probability v
  change (∫ z, crossRight d z ∂vectorGaussian v) = 0
  rw [(crossRight d).integral_comp_id_comm ((vectorGaussian_memLp v).integrable (by norm_num)),
    vectorGaussian_mean, map_zero]

lemma vectorGaussian_cross_sq (v : NNReal) (d : R3) :
    (∫ z, ‖cross3 z d‖ ^ 2 ∂vectorGaussian v) ≤ 3 * (v : ℝ) * ‖d‖ ^ 2 := by
  let := vectorGaussian_probability v
  have hc : MemLp (fun z => cross3 z d) 2 (vectorGaussian v) :=
    (vectorGaussian_memLp v).continuousLinearMap_comp (crossRight d)
  calc
    _ ≤ ∫ z, ‖z‖ ^ 2 * ‖d‖ ^ 2 ∂vectorGaussian v :=
      integral_mono hc.integrable_norm_pow' ((vectorGaussian_memLp v).integrable_norm_pow'.mul_const _)
        (fun z => cross3_sq_le z d)
    _ = _ := by rw [integral_mul_const, vectorGaussian_sq]

lemma gaussian_cross_sum_bound {ι : Type*} [Fintype ι] (v : NNReal) (d : ι → R3) :
    (∫⁻ z, ENNReal.ofReal (‖(1/2 : ℝ) • ∑ i, cross3 (z i) (d i)‖ ^ 2)
      ∂Measure.pi (fun _ : ι => vectorGaussian v)) ≤
      ENNReal.ofReal ((3/4 : ℝ) * (v : ℝ) * ∑ i, ‖d i‖ ^ 2) := by
  let := vectorGaussian_probability v
  have hc (i : ι) : MemLp (fun z => cross3 z (d i)) 2 (vectorGaussian v) :=
    (vectorGaussian_memLp v).continuousLinearMap_comp (crossRight (d i))
  have hz (i : ι) (c : Fin 3) : (∫ z, cross3 z (d i) c ∂vectorGaussian v) = 0 := by
    have he := congrArg (fun x : R3 => x c) (vectorGaussian_cross_mean v (d i))
    rw [eval_integral_piLp (fun j => ((hc i).eval_piLp j).integrable (by norm_num)) c] at he
    exact he
  have hs : MemLp (fun z : ι → R3 => ∑ i, cross3 (z i) (d i)) 2
      (Measure.pi (fun _ => vectorGaussian v)) :=
    memLp_finsetSum _ (fun i _ => (hc i).comp_measurePreserving (measurePreserving_eval _ i))
  have hsum := centered_norm_sq_sum_pi (fun _ : ι => vectorGaussian v) _ hc hz
  have hbound : (∫ z, ‖∑ i, cross3 (z i) (d i)‖ ^ 2
      ∂Measure.pi (fun _ : ι => vectorGaussian v)) ≤ 3 * (v : ℝ) * ∑ i, ‖d i‖ ^ 2 := by
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => vectorGaussian_cross_sq v (d i))
  have hscaled : Integrable (fun z : ι → R3 =>
      ‖(1/2 : ℝ) • ∑ i, cross3 (z i) (d i)‖ ^ 2)
      (Measure.pi (fun _ : ι => vectorGaussian v)) :=
    (hs.const_smul (1/2 : ℝ)).integrable_norm_pow'
  rw [← ofReal_integral_eq_lintegral_ofReal hscaled (ae_of_all _ (fun _ => sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2), mul_pow]
  rw [integral_const_mul]
  nlinarith

lemma vectorGaussian_energy {ι : Type*} [Fintype ι] (v : NNReal) :
    (∫⁻ z : ι → R3, ENNReal.ofReal (∑ i, ‖z i‖ ^ 2)
      ∂Measure.pi (fun _ => vectorGaussian v)) = ENNReal.ofReal (3 * (v : ℝ) * Fintype.card ι) := by
  let := vectorGaussian_probability v
  have hi (i : ι) : Integrable (fun z : ι → R3 => ‖z i‖ ^ 2)
      (Measure.pi (fun _ => vectorGaussian v)) :=
    ((vectorGaussian_memLp v).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => vectorGaussian v) i)).integrable_norm_pow'
  have hsum : Integrable (fun z : ι → R3 => ∑ i, ‖z i‖ ^ 2)
      (Measure.pi (fun _ => vectorGaussian v)) :=
    integrable_finsetSum _ (fun i _ => hi i)
  rw [← ofReal_integral_eq_lintegral_ofReal hsum
    (ae_of_all _ (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : ι) : (∫ z : ι → R3, ‖z i‖ ^ 2 ∂Measure.pi (fun _ => vectorGaussian v)) =
      3 * (v : ℝ) := by
    rw [integral_comp_eval (μ := fun _ : ι => vectorGaussian v) (i := i)
      (f := fun z : R3 => ‖z‖ ^ 2) (by fun_prop), vectorGaussian_sq]
  simp_rw [he]
  simp [mul_comm]

end SFLean.Full.W.PATH002

module

public import SFLean.W.MGX019.WienerCore
public import SFLean.W.ARW019.Moments
public import SFLean.Full.Area.MomentProofs

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX019

open SFLean.Full.Defs.Paths SFLean.Full.Area

def crossLeft (u : R3) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 u
      map_add' := by
        intro v w
        ext i
        fin_cases i <;> simp [cross3, cross_apply] <;> ring
      map_smul' := by
        intro c v
        ext i
        fin_cases i <;> simp [cross3, cross_apply] }

theorem endpoint_memLp : MemLp (fun w : Path => w oneTime) 2 wiener3 :=
  SFLean.Full.W.ARW019.eval_memLp oneTime (by norm_num)

theorem endpoint_mean : (∫ w : Path, w oneTime ∂wiener3) = 0 := by
  let := SFLean.Full.W.ARW019.noise_probability
  let := SFLean.Full.W.ARW019.wiener3_probability
  ext i
  change (∫ w : Path, w oneTime ∂wiener3) i = (0 : ℝ)
  rw [eval_integral_piLp (fun j => (endpoint_memLp.eval_piLp j).integrable
    (by norm_num))]
  rw [wiener3, integral_map (f := fun w : Path => w oneTime i)
    SFLean.Full.W.ARW054.measurable_seriesPath.aemeasurable
    (endpoint_memLp.eval_piLp i).aestronglyMeasurable]
  change (∫ ξ : Noise3, wienerPath (ξ i) oneTime ∂noise3Law) = 0
  rw [noise3Law, integral_comp_eval (μ := fun _ : Fin 3 => noiseLaw) (i := i)
    (f := fun ω : Noise => wienerPath ω oneTime)
    ((ContinuousMap.measurable_eval oneTime).comp measurable_wienerPath).aestronglyMeasurable]
  exact OAI.HardSphere.Wiener.path_mean oneTime

theorem endpoint_product (i j : Fin 3) :
    (∫ w : Path, w oneTime i * w oneTime j ∂wiener3) = delta i j := by
  rw [wiener3, integral_map (f := fun w : Path => w oneTime i * w oneTime j)
    SFLean.Full.W.ARW054.measurable_seriesPath.aemeasurable
    ((endpoint_memLp.eval_piLp i).integrable_mul
      (endpoint_memLp.eval_piLp j)).aestronglyMeasurable]
  have hstart (ξ : Noise3) : seriesPath ξ zeroTime = 0 :=
    SFLean.Full.W.ARW053.seriesPath_zero OAIBridge.gaussian_series ξ
  have hh := SFLean.Full.W.ARW049.seriesIncrement_secondMoment zeroTime oneTime
    (by norm_num [zeroTime, oneTime]) i j
  simp only [hstart, sub_zero] at hh
  simpa only [oneTime, zeroTime, sub_zero, one_mul] using hh

theorem endpoint_linear_sq (a b : ℝ) (i j : Fin 3) (hij : i ≠ j) :
    (∫ w : Path, (a * w oneTime i - b * w oneTime j)^2 ∂wiener3) = a^2 + b^2 := by
  have hi := endpoint_memLp.eval_piLp i
  have hj := endpoint_memLp.eval_piLp j
  have hsq : Integrable (fun w : Path => a^2 * (w oneTime i)^2 +
      b^2 * (w oneTime j)^2) wiener3 :=
    (hi.integrable_sq.const_mul _).add (hj.integrable_sq.const_mul _)
  have hmul : Integrable (fun w : Path => (2*a*b) *
      (w oneTime i * w oneTime j)) wiener3 := (hi.integrable_mul hj).const_mul _
  calc
    _ = ∫ w : Path, (a^2 * (w oneTime i)^2 + b^2 * (w oneTime j)^2) -
        (2*a*b) * (w oneTime i * w oneTime j) ∂wiener3 := by
      apply integral_congr_ae
      exact ae_of_all _ (fun w => by ring)
    _ = _ := by
      rw [integral_sub hsq hmul,
        integral_add (hi.integrable_sq.const_mul _) (hj.integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [pow_two, endpoint_product, delta, ite_true, ite_false, hij,
        mul_one, mul_zero, sub_zero]

theorem endpoint_cross_memLp (u : R3) :
    MemLp (fun w : Path => cross3 u (w oneTime)) 2 wiener3 :=
  endpoint_memLp.continuousLinearMap_comp (crossLeft u)

theorem endpoint_cross_mean (u : R3) :
    (∫ w : Path, cross3 u (w oneTime) ∂wiener3) = 0 := by
  let := SFLean.Full.W.ARW019.wiener3_probability
  change (∫ w : Path, crossLeft u (w oneTime) ∂wiener3) = 0
  rw [(crossLeft u).integral_comp_comm (endpoint_memLp.integrable (by norm_num)),
    endpoint_mean, map_zero]

theorem integral_norm_sq_coordinates {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → R3} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ∑ i : Fin 3, ∫ x, (f x i)^2 ∂μ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum Finset.univ (fun i _ => (hf.eval_piLp i).integrable_sq)

theorem endpoint_cross_square (u : R3) :
    (∫ w : Path, ‖cross3 u (w oneTime)‖^2 ∂wiener3) = 2 * ‖u‖^2 := by
  rw [integral_norm_sq_coordinates (endpoint_cross_memLp u)]
  simp only [Fin.sum_univ_succ]
  change (∫ w : Path, (u 1 * w oneTime 2 - u 2 * w oneTime 1)^2 ∂wiener3) +
      ((∫ w : Path, (u 2 * w oneTime 0 - u 0 * w oneTime 2)^2 ∂wiener3) +
      ((∫ w : Path, (u 0 * w oneTime 1 - u 1 * w oneTime 0)^2 ∂wiener3) + 0)) = _
  rw [endpoint_linear_sq _ _ _ _ (by decide), endpoint_linear_sq _ _ _ _ (by decide),
    endpoint_linear_sq _ _ _ _ (by decide), norm_sq_three]
  ring

theorem area_endpoint_cross (u : R3) :
    Integrable (fun w : Path => inner ℝ (singleArea 0 w) (cross3 u (w oneTime))) wiener3 ∧
    (∫ w : Path, inner ℝ (singleArea 0 w) (cross3 u (w oneTime)) ∂wiener3) = 0 := by
  have hB := wiener_core.1.2.1
  have hC := endpoint_cross_memLp u
  have hi (i : Fin 3) :
      Integrable (fun w : Path => singleArea 0 w i * cross3 u (w oneTime) i) wiener3 :=
    (hB.eval_piLp i).integrable_mul (hC.eval_piLp i)
  have hz (i : Fin 3) :
      (∫ w : Path, singleArea 0 w i * cross3 u (w oneTime) i ∂wiener3) = 0 := by
    obtain ⟨hint, hzero⟩ := wiener_core.2.2 (fun z => cross3 u z i)
      (by unfold cross3 crossProduct; fun_prop) (hC.eval_piLp i)
    have hh := congrArg (fun v : R3 => v i) hzero
    rw [eval_integral_piLp (fun j => hint.eval_piLp j)] at hh
    simpa only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_comm] using hh
  have heq (w : Path) : inner ℝ (singleArea 0 w) (cross3 u (w oneTime)) =
      ∑ i : Fin 3, singleArea 0 w i * cross3 u (w oneTime) i := by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [heq]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i), by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [hz, Finset.sum_const_zero]⟩

end SFLean.Full.W.MGX019

module

public import SFLean.W.THW002.Transport
public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THW002
open SFLean.Full.Thermal.Energy

def complexPart : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

lemma complexPart_abs_le (b : Bool) (z : ℂ) : |complexPart b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

lemma toLp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [OAI.IndicatorStrong.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

lemma toLp_sub_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f-hg.toLp g‖^2 = ∫ x, ‖f x-g x‖^2 ∂μ := by
  rw [← MemLp.toLp_sub hf hg, toLp_norm_sq]
  rfl

lemma complexPart_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (b : Bool) :
    Integrable (fun x => (complexPart b (f x))^2) μ := by
  have hp := hf.continuousLinearMap_comp (complexPart b)
  exact (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp

lemma complexPart_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (b : Bool) :
    (∫ x, (complexPart b (f x))^2 ∂μ) ≤ ‖hf.toLp f‖^2 := by
  rw [toLp_norm_sq]
  apply integral_mono (complexPart_integrable_sq hf b)
    (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  intro x
  have h := complexPart_abs_le b (f x)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  simpa only [sq_abs] using hsq

lemma complex_norm_sq_parts (z : ℂ) :
    ‖z‖^2 = (complexPart false z)^2 + (complexPart true z)^2 := by
  simpa [complexPart, Complex.normSq_apply, pow_two] using Complex.sq_norm z

theorem cubeScalar_zero_finiteDimensional (c : Point) (l : ℝ) :
    FiniteDimensional ℂ (CubeScalar 0 c l) := by
  have hm : cubeLaw 0 c l = Measure.dirac (0 : Config 0) :=
    Measure.pi_of_empty _ _
  let : IsFiniteMeasure (cubeLaw 0 c l) := by rw [hm]; infer_instance
  let F : ℂ →L[ℂ] CubeScalar 0 c l := Lp.constL 2 (cubeLaw 0 c l) ℂ
  apply Module.Finite.of_surjective F.toLinearMap
  intro u
  refine ⟨u 0, ?_⟩
  change Lp.const 2 (cubeLaw 0 c l) (u 0) = u
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 (cubeLaw 0 c l) (u 0)] with X hX
  exact hX.trans (congrArg u (Subsingleton.elim _ _))

end SFLean.Full.W.THW002

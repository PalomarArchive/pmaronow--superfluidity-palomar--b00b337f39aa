module

public import SFLean.W.NIX039.Calculus

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

theorem torusDerivative_mul {n : ℕ} {L : Length}
    {f g : Configuration n L → ℂ} {X : Configuration n L}
    (hf : DifferentiableAt ℝ (fun Z => f (project n L Z)) (representative n L X))
    (hg : DifferentiableAt ℝ (fun Z => g (project n L Z)) (representative n L X))
    (p : Direction n) :
    torusDerivative n L (fun Z => f Z * g Z) p X =
      torusDerivative n L f p X * g X + f X * torusDerivative n L g p X := by
  unfold torusDerivative
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show project n L (representative n L X) = X from
    OAI.HardSphere.project_representative n L X]
  ring

theorem hasWeakGradient_classical {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K (fun Z => f (project n L Z))) :
    HasWeakGradient n L f (fun p => (torusDerivative_memLp hf p).toLp
      (torusDerivative n L f p)) := by
  letI := torusLaw_finite n L
  have hc : Continuous f := OAI.HardSphere.continuous_of_continuous_lift hf.continuous
  have hm : MemLp f 2 (torusLaw n L) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hm, ?_⟩
  intro τ hτ p
  have hτc : Continuous τ := OAI.HardSphere.continuous_of_continuous_lift hτ.continuous
  have hτm : MemLp τ 2 (torusLaw n L) :=
    hτc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hτd : Continuous (torusDerivative n L τ p) :=
    OAI.HardSphere.continuous_coordDerivative hτ p
  have hτdm : MemLp (torusDerivative n L τ p) 2 (torusLaw n L) :=
    hτd.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := hm.integrable_mul hτdm
  have hj := (torusDerivative_memLp hf p).integrable_mul hτm
  change Integrable (fun X => f X * torusDerivative n L τ p X) (torusLaw n L) at hi
  change Integrable (fun X => torusDerivative n L f p X * τ X) (torusLaw n L) at hj
  have hj' : (fun X => (torusDerivative_memLp hf p).toLp (torusDerivative n L f p) X * τ X)
      =ᵐ[torusLaw n L] (fun X => torusDerivative n L f p X * τ X) := by
    filter_upwards [(torusDerivative_memLp hf p).coeFn_toLp] with X hX
    rw [hX]
  refine ⟨hi, hj.congr hj'.symm, ?_⟩
  obtain ⟨C, hC⟩ := smooth_lift_lipschitz hτ
  obtain ⟨B, hB⟩ := mul_lift_lipschitz hf hC
  have he : torusDerivative n L (fun X => f X * τ X) p =ᵐ[torusLaw n L]
      (fun X => torusDerivative n L f p X * τ X + f X * torusDerivative n L τ p X) := by
    filter_upwards [ae_lift_differentiable_of_lift hf] with X hX
    exact torusDerivative_mul hX ((hτ.differentiable (by simp)) _) p
  have hz := (integral_congr_ae he).symm.trans (integral_torusDerivative_eq_zero hB p)
  rw [integral_add hj hi] at hz
  rw [integral_congr_ae hj']
  exact eq_neg_of_add_eq_zero_right hz

theorem weakGradient_eq_torusDerivative (hu : WeakGradientUniqueStatement)
    {n : ℕ} {L : Length} {f : Configuration n L → ℂ} {K : ℝ≥0}
    {g : Direction n → TorusL2 n L}
    (hf : LipschitzWith K (fun Z => f (project n L Z))) (hg : HasWeakGradient n L f g) :
    ∀ᵐ X ∂torusLaw n L, ∀ p, g p X = torusDerivative n L f p X := by
  have he := hu n L f g _ hg (hasWeakGradient_classical hf)
  rw [he]
  exact ae_all_iff.2 fun p => (torusDerivative_memLp hf p).coeFn_toLp

end SFLean.Full.W.NIX039

module

public import SFLean.W.THW010.Spectralization
public import SFLean.W.THW009.StateOperator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.THX006

open InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def covariance (μ : Measure Ω) (v : Ω → H) : H →L[ℂ] H :=
  ∫ x, rankOne ℂ (v x) (v x) ∂μ

theorem rankOne_integrable {μ : Measure Ω} {v : Ω → H}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ) :
    Integrable (fun x => rankOne ℂ (v x) (v x)) μ := by
  have hc : Continuous (fun x : H => rankOne ℂ x x) := by
    simp only [rankOne_def]
    fun_prop
  apply h₂.mono' (hc.comp_aestronglyMeasurable hv)
  exact Filter.Eventually.of_forall (fun x => by simp [pow_two])

theorem covariance_pair {μ : Measure Ω} {v : Ω → H}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (u w : H) :
    inner ℂ u (covariance μ v w) =
      ∫ x, inner ℂ u (v x) * inner ℂ (v x) w ∂μ := by
  have hi := rankOne_integrable hv h₂
  have hw : Integrable (fun x => rankOne ℂ (v x) (v x) w) μ :=
    (ContinuousLinearMap.apply ℂ H w).integrable_comp hi
  rw [covariance, ContinuousLinearMap.integral_apply hi,
    ← integral_inner (𝕜 := ℂ) hw u]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp [rankOne_apply, inner_smul_right, mul_comm])

theorem covariance_diagonal {μ : Measure Ω} {v : Ω → H}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (u : H) :
    inner ℂ u (covariance μ v u) =
      ((∫ x, ‖inner ℂ u (v x)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [covariance_pair hv h₂, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [← inner_conj_symm (𝕜 := ℂ) (v x) u, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq])

theorem covariance_positive {μ : Measure Ω} {v : Ω → H}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ) :
    0 ≤ covariance μ v := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  rw [← inner_conj_symm (𝕜 := ℂ) (covariance μ v x) x, covariance_diagonal hv h₂]
  simp only [map_natCast, Complex.conj_ofReal, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg (fun y => sq_nonneg _)⟩

theorem hilbertBasis_index_countable [TopologicalSpace.SeparableSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) : Countable ι := by
  let s : Set ι := ⋃ n : ℕ,
    Function.support (fun i => ‖inner ℂ (b i) (TopologicalSpace.denseSeq H n)‖ ^ 2)
  have hs : s.Countable := Set.countable_iUnion (fun n =>
    (OAI.HardSphere.Density.parseval b (TopologicalSpace.denseSeq H n)).summable.countable_support)
  have hmem (i : ι) : i ∈ s := by
    by_contra hi
    have hz (n : ℕ) : inner ℂ (b i) (TopologicalSpace.denseSeq H n) = 0 := by
      have hni : i ∉ Function.support
          (fun k => ‖inner ℂ (b k) (TopologicalSpace.denseSeq H n)‖ ^ 2) := by
        intro h
        exact hi (Set.mem_iUnion.mpr ⟨n, h⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (not_not.mp hni))
    have hself : inner ℂ (b i) (b i) = 0 :=
      (TopologicalSpace.denseRange_denseSeq H).induction_on
        (p := fun x : H => inner ℂ (b i) x = 0) (b i)
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hz
    exact b.orthonormal.ne_zero i (inner_self_eq_zero.mp hself)
  exact Set.countable_univ_iff.mp (hs.mono (fun i _ => hmem i))

theorem covariance_trace {μ : Measure Ω} {v : Ω → H} {ι : Type*}
    [Countable ι] (b : HilbertBasis ι ℂ H)
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ) :
    HasSum (fun i => (inner ℂ (b i) (covariance μ v (b i))).re)
      (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have hc (i : ι) : Continuous (fun y : H => ‖inner ℂ (b i) y‖ ^ 2) := by fun_prop
  have ht : Integrable (fun x => ∑' i, ‖inner ℂ (b i) (v x)‖ ^ 2) μ :=
    h₂.congr (Filter.Eventually.of_forall (fun x =>
      (OAI.HardSphere.Density.parseval b (v x)).tsum_eq.symm))
  have hs := hasSum_integral_of_dominated_convergence
    (fun i x => ‖inner ℂ (b i) (v x)‖ ^ 2)
    (fun i => (hc i).comp_aestronglyMeasurable hv)
    (fun i => Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]))
    (Filter.Eventually.of_forall (fun x =>
      (OAI.HardSphere.Density.parseval b (v x)).summable)) ht
    (Filter.Eventually.of_forall (fun x =>
      OAI.HardSphere.Density.parseval b (v x)))
  simpa only [covariance_diagonal hv h₂, Complex.ofReal_re] using hs

theorem covariance_norm_le {μ : Measure Ω} {v : Ω → H}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ) :
    ‖covariance μ v‖ ≤ ∫ x, ‖v x‖ ^ 2 ∂μ := by
  simpa only [covariance, norm_rankOne, pow_two] using
    norm_integral_le_integral_norm (fun x => rankOne ℂ (v x) (v x))

theorem covariance_operator [TopologicalSpace.SeparableSpace H]
    {μ : Measure Ω} {v : Ω → H}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hmass : (∫ x, ‖v x‖ ^ 2 ∂μ) = 1) :
    ∃ A : OAI.HardSphere.Density.Operator H, A.toCLM = covariance μ v := by
  let b := OAI.HardSphere.Density.basis H
  letI := hilbertBasis_index_countable b
  exact ⟨⟨covariance μ v, covariance_positive hv h₂,
    hmass ▸ covariance_trace b hv h₂⟩, rfl⟩

end SFLean.Full.W.THX006

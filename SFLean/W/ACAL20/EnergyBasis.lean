module

public import SFLean.W.THX006.Covariance
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

open Classical Set MeasureTheory
open scoped Topology BigOperators

namespace SFLean.Full.W.ACAL20

universe u

theorem compact_injective_basis
    {E : Type u} {H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : E →L[ℂ] H) (hc : IsCompactOperator J) (hi : Function.Injective J) :
    ∃ (I : Type u) (b : HilbertBasis I ℂ E) (f : I → H),
      ∀ i u, inner ℂ (b i) u = inner ℂ (f i) (J u) := by
  obtain ⟨I, b, e, he⟩ := THW010.exists_eigenbasis
    (hc.clm_comp J.adjoint) (ContinuousLinearMap.isPositive_adjoint_comp_self J).isSymmetric
  have hne (i : I) : e i ≠ 0 := by
    intro h
    have hk : J (b i) = 0 := by
      have hz : (J.adjoint.comp J) (b i) = 0 := by simpa [h] using he i
      have hm : b i ∈ (J.adjoint.comp J).ker := hz
      rw [ContinuousLinearMap.ker_adjoint_comp_self] at hm
      exact hm
    exact b.orthonormal.ne_zero i (hi (by simpa using hk))
  refine ⟨I, b, fun i => (e i)⁻¹ • J (b i), ?_⟩
  intro i u
  have hbi : J.adjoint ((e i)⁻¹ • J (b i)) = b i := by
    rw [map_smul]
    change (e i)⁻¹ • (J.adjoint.comp J) (b i) = _
    rw [he, inv_smul_smul₀ (hne i)]
  rw [← ContinuousLinearMap.adjoint_inner_left, hbi]

theorem graph_norm_hasSum
    {E : Type u} {H Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace Ω] {μ : Measure Ω} {v : Ω → E}
    (hv : AEStronglyMeasurable v μ) (h₂ : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (J : E →L[ℂ] H) (hc : IsCompactOperator J) (hi : Function.Injective J)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (q : ℕ → E)
    (hp : ∀ f : H, HasSum (fun n => w n * ‖inner ℂ f (J (q n))‖ ^ 2)
      (∫ x, ‖inner ℂ f (J (v x))‖ ^ 2 ∂μ)) :
    HasSum (fun n => w n * ‖q n‖ ^ 2) (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  obtain ⟨I, b, f, hf⟩ := compact_injective_basis J hc hi
  let := THX006.hilbertBasis_index_countable b
  have hcol (i : I) : HasSum (fun n => w n * ‖inner ℂ (b i) (q n)‖ ^ 2)
      (∫ x, ‖inner ℂ (b i) (v x)‖ ^ 2 ∂μ) := by
    simpa only [hf] using hp (f i)
  have htotal : HasSum
      (fun i => ∫ x, ‖inner ℂ (b i) (v x)‖ ^ 2 ∂μ) (∫ x, ‖v x‖ ^ 2 ∂μ) := by
    simpa only [THX006.covariance_diagonal hv h₂, Complex.ofReal_re] using
      THX006.covariance_trace b hv h₂
  have hs : Summable (fun z : I × ℕ => w z.2 * ‖inner ℂ (b z.1) (q z.2)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (hw z.2) (sq_nonneg _))).mpr
    exact ⟨fun i => (hcol i).summable,
      by simpa only [(hcol _).tsum_eq] using htotal.summable⟩
  have hrow (n : ℕ) : (∑' i, w n * ‖inner ℂ (b i) (q n)‖ ^ 2) = w n * ‖q n‖ ^ 2 :=
    ((OAI.HardSphere.Density.parseval b (q n)).mul_left (w n)).tsum_eq
  have he : (∑' n, w n * ‖q n‖ ^ 2) = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    calc
      _ = ∑' n, ∑' i, w n * ‖inner ℂ (b i) (q n)‖ ^ 2 := tsum_congr (fun n => (hrow n).symm)
      _ = ∑' i, ∑' n, w n * ‖inner ℂ (b i) (q n)‖ ^ 2 := hs.tsum_comm
      _ = _ := by simp only [(hcol _).tsum_eq]; exact htotal.tsum_eq
  have hn : Summable (fun n => w n * ‖q n‖ ^ 2) := by
    simpa only [Prod.swap, hrow] using hs.prod_symm.prod
  exact he ▸ hn.hasSum

end SFLean.Full.W.ACAL20

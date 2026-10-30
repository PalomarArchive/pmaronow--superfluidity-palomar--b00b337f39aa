module

public import SFLean.W.THW009.StateOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID02

variable {H E F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem rank_summable (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * ‖v k‖ ^ 2)) :
    Summable (THW009.weightedRank w v) := by
  apply Summable.of_norm
  simpa only [THW009.weightedRank, norm_smul, InnerProductSpace.norm_rankOne,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _), ← pow_two] using hs

theorem adjoint_denseRange (J : H →L[ℂ] E) (hJ : Function.Injective J) :
    DenseRange J.adjoint := by
  have hk : J.ker = ⊥ := LinearMap.ker_eq_bot.mpr hJ
  have hd : J.adjoint.range.topologicalClosure = ⊤ := by
    rw [← J.orthogonal_ker, hk]
    simp
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hd

theorem quadratic_order_of_embedding (J : H →L[ℂ] E) (hJ : Function.Injective J)
    (T U : H →L[ℂ] H)
    (h : ∀ x, (inner ℂ (J.adjoint x) (T (J.adjoint x))).re ≤
      (inner ℂ (J.adjoint x) (U (J.adjoint x))).re) :
    ∀ y, (inner ℂ y (T y)).re ≤ (inner ℂ y (U y)).re := by
  have hc : IsClosed {y : H | (inner ℂ y (T y)).re ≤ (inner ℂ y (U y)).re} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.inner T.continuous))
      (Complex.continuous_re.comp (continuous_id.inner U.continuous))
  have hs : Set.range J.adjoint ⊆
      {y : H | (inner ℂ y (T y)).re ≤ (inner ℂ y (U y)).re} := by
    rintro _ ⟨x, rfl⟩
    exact h x
  exact fun y => (closure_minimal hs hc) (adjoint_denseRange J hJ y)

omit [CompleteSpace H] [CompleteSpace E] in
theorem image_energy_summable (L : H →L[ℂ] E)
    (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * ‖v k‖ ^ 2)) :
    Summable (fun k => w k * ‖L (v k)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (sq_nonneg _))
    (f := fun k => (w k * ‖v k‖ ^ 2) * ‖L‖ ^ 2) ?_ (hs.mul_right _)
  intro k
  have hn := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (v k)) 2
  nlinarith [mul_le_mul_of_nonneg_left hn (hw k)]

theorem rank_image_trace {I : Type*} (b : HilbertBasis I ℂ E)
    (L : H →L[ℂ] E) (w : ℕ → ℝ) (v : ℕ → H)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * ‖v k‖ ^ 2)) :
    HasSum (fun i => (inner ℂ (L.adjoint (b i))
      ((∑' k, THW009.weightedRank w v k) (L.adjoint (b i)))).re)
      (∑' k, w k * ‖L (v k)‖ ^ 2) := by
  have hrow (k : ℕ) : HasSum
      (fun i => w k * ‖inner ℂ (b i) (L (v k))‖ ^ 2)
      (w k * ‖L (v k)‖ ^ 2) :=
    (OAI.HardSphere.Density.parseval b (L (v k))).mul_left (w k)
  have hd : Summable (fun z : ℕ × I =>
      w z.1 * ‖inner ℂ (b z.2) (L (v z.1))‖ ^ 2) := by
    apply (summable_prod_of_nonneg
      (fun z => mul_nonneg (hw z.1) (sq_nonneg _))).mpr
    refine ⟨fun k => (hrow k).summable, ?_⟩
    simpa only [(hrow _).tsum_eq] using image_energy_summable L w v hw hs
  have ht : (∑' i, ∑' k, w k * ‖inner ℂ (b i) (L (v k))‖ ^ 2) =
      ∑' k, w k * ‖L (v k)‖ ^ 2 := by
    exact hd.tsum_comm.trans (by simp only [(hrow _).tsum_eq])
  have hh : HasSum (fun i => ∑' k, w k * ‖inner ℂ (b i) (L (v k))‖ ^ 2)
      (∑' k, w k * ‖L (v k)‖ ^ 2) := ht ▸ hd.prod_symm.prod.hasSum
  apply hh.congr_fun
  intro i
  rw [← (THW009.weightedRank_diagonal_hasSum w v (rank_summable w v hw hs)
    (L.adjoint (b i))).tsum_eq]
  exact tsum_congr (fun k => by rw [L.adjoint_inner_left])

theorem image_energy_mono (J : H →L[ℂ] E) (hJ : Function.Injective J)
    (L : H →L[ℂ] F) (p q : ℕ → ℝ) (v w : ℕ → H)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hps : Summable (fun k => p k * ‖v k‖ ^ 2))
    (hqs : Summable (fun k => q k * ‖w k‖ ^ 2))
    (c : ℝ)
    (horder : ∀ x, (inner ℂ (J.adjoint x)
      ((∑' k, THW009.weightedRank q w k) (J.adjoint x))).re ≤
      c * (inner ℂ (J.adjoint x)
        ((∑' k, THW009.weightedRank p v k) (J.adjoint x))).re) :
    (∑' k, q k * ‖L (w k)‖ ^ 2) ≤ c * ∑' k, p k * ‖L (v k)‖ ^ 2 := by
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ F
  have hd := quadratic_order_of_embedding J hJ
    (∑' k, THW009.weightedRank q w k)
    (c • ∑' k, THW009.weightedRank p v k) (by
      simpa [inner_smul_right_eq_smul] using horder)
  have htq := rank_image_trace b L q w hq hqs
  have htp := (rank_image_trace b L p v hp hps).mul_left c
  rw [← htq.tsum_eq, ← htp.tsum_eq]
  apply htq.summable.tsum_le_tsum ?_ htp.summable
  intro i
  simpa [inner_smul_right_eq_smul] using
    hd (L.adjoint (b i))

end SFLean.Full.W.RESID02

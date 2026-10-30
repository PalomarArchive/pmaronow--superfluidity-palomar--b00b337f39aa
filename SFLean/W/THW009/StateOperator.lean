module

public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import OAI.Analysis.HardSphere.Density.DensityOperators

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.THW009

open SFLean.Full.Thermal.Energy InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def weightedRank (w : ℕ → ℝ) (v : ℕ → H) (k : ℕ) : H →L[ℂ] H :=
  (w k : ℂ) • rankOne ℂ (v k) (v k)

omit [CompleteSpace H] in
lemma weightedRank_norm (w : ℕ → ℝ) (v : ℕ → H)
    (hw : ∀ k, 0 ≤ w k) (hv : ∀ k, 0 < w k → ‖v k‖ = 1) (k : ℕ) :
    ‖weightedRank w v k‖ = w k := by
  by_cases hk : w k = 0
  · simp [weightedRank, hk]
  · simp [weightedRank, norm_smul, abs_of_nonneg (hw k), hv k (lt_of_le_of_ne (hw k) (Ne.symm hk))]

lemma weightedRank_summable (w : ℕ → ℝ) (v : ℕ → H)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable w)
    (hv : ∀ k, 0 < w k → ‖v k‖ = 1) : Summable (weightedRank w v) := by
  apply Summable.of_norm
  simpa only [weightedRank_norm w v hw hv] using hs

lemma weightedRank_positive (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ ∑' k, weightedRank w v k := by
  apply tsum_nonneg
  intro k
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  exact (isPositive_rankOne_self (v k)).smul_of_nonneg (by exact_mod_cast hw k)

omit [CompleteSpace H] in
lemma weightedRank_pair (w : ℕ → ℝ) (v : ℕ → H)
    (hs : Summable (weightedRank w v)) (x y : H) :
    inner ℂ x ((∑' k, weightedRank w v k) y) =
      ∑' k, (w k : ℂ) * inner ℂ x (v k) * inner ℂ (v k) y := by
  have h := (hasSum_apply hs.hasSum y).mapL (innerSL ℂ x)
  simpa [weightedRank, inner_smul_right, mul_comm, mul_left_comm, mul_assoc]
    using h.tsum_eq.symm

omit [CompleteSpace H] in
lemma weightedRank_diagonal (w : ℕ → ℝ) (v : ℕ → H) (k : ℕ) (x : H) :
    (inner ℂ x (weightedRank w v k x)).re = w k * ‖inner ℂ x (v k)‖^2 := by
  simp only [weightedRank, smul_apply, rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm (v k) x, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

lemma weightedRank_diagonal_hasSum (w : ℕ → ℝ) (v : ℕ → H)
    (hs : Summable (weightedRank w v)) (x : H) :
    HasSum (fun k => w k * ‖inner ℂ x (v k)‖^2)
      (inner ℂ x ((∑' k, weightedRank w v k) x)).re := by
  have h := ((hasSum_apply hs.hasSum x).mapL (innerSL ℂ x)).mapL Complex.reCLM
  simpa only [Function.comp_def, Complex.reCLM_apply, innerSL_apply_apply,
    weightedRank_diagonal] using h

lemma weightedRank_trace {ι : Type*} (b : HilbertBasis ι ℂ H)
    (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (hv : ∀ k, 0 < w k → ‖v k‖ = 1) :
    HasSum (fun i => (inner ℂ (b i) ((∑' k, weightedRank w v k) (b i))).re) 1 := by
  have hrow (k : ℕ) : HasSum (fun i => w k * ‖inner ℂ (b i) (v k)‖^2) (w k) := by
    by_cases hk : w k = 0
    · simp [hk]
    · have hn := hv k (lt_of_le_of_ne (hw k) (Ne.symm hk))
      simpa only [hn, one_pow, mul_one] using
        (OAI.HardSphere.Density.parseval b (v k)).mul_left (w k)
  have hd : Summable (fun z : ℕ × ι => w z.1 * ‖inner ℂ (b z.2) (v z.1)‖^2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (hw z.1) (sq_nonneg _))).mpr
    refine ⟨fun k => (hrow k).summable, ?_⟩
    simpa only [(hrow _).tsum_eq] using hs.summable
  have ht : (∑' i, ∑' k, w k * ‖inner ℂ (b i) (v k)‖^2) = 1 := by
    exact hd.tsum_comm.trans (by simpa only [(hrow _).tsum_eq] using hs.tsum_eq)
  have hc := hd.prod_symm.prod
  have ho := weightedRank_summable w v hw hs.summable hv
  have he (i : ι) := (weightedRank_diagonal_hasSum w v ho (b i)).tsum_eq
  have hc' : HasSum (fun i => ∑' k, w k * ‖inner ℂ (b i) (v k)‖^2) 1 :=
    ht ▸ hc.hasSum
  exact hc'.congr_fun (fun i => (he i).symm)

theorem StateOperatorStatement_holds : SFLean.Full.Thermal.Energy.StateOperatorStatement := by
  intro g r j O σ hσ
  have hn : ∀ k, 0 < σ.weight k → ‖(σ.vector k).1‖ = 1 := fun k hk => (hσ.2.2.1 k hk).2
  let A : OAI.HardSphere.Density.Operator (Scalar g j) :=
    { toCLM := ∑' k, weightedRank σ.weight (fun k => (σ.vector k).1) k
      positive := weightedRank_positive σ.weight _ hσ.1
      trace_one := weightedRank_trace (OAI.HardSphere.Density.basis (Scalar g j))
        σ.weight _ hσ.1 hσ.2.1 hn }
  refine ⟨A, ?_⟩
  intro u v
  exact weightedRank_pair σ.weight _
    (weightedRank_summable σ.weight _ hσ.1 hσ.2.1.summable hn) u v

end SFLean.Full.W.THW009

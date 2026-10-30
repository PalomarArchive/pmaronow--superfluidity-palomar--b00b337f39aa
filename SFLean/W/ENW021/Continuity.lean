module

public import SFLean.Full.Entropy.Relative
public import SFLean.Full.Entropy.Vendor.TraceBasics
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace SFLean.Full.W.ENW021
noncomputable section

open scoped BigOperators ENNReal Topology
open Filter SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite extended trace distance bounds the operator norm of the difference. -/
theorem norm_sub_le_distance (a : HilbertBasis ℕ ℂ E) (T S : E →L[ℂ] E)
    (hd : traceDistance a T S ≠ ⊤) : ‖T - S‖ ≤ (traceDistance a T S).toReal := by
  have hp : (CFC.abs (T - S)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg _)
  have hn (i : ℕ) : 0 ≤ diagonal a (CFC.abs (T - S)) i :=
    hp.re_inner_nonneg_right (a i)
  have hs : Summable (diagonal a (CFC.abs (T - S))) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using
      (ENNReal.summable_toReal (f := fun i => ENNReal.ofReal
        (diagonal a (CFC.abs (T - S)) i)) hd)
  have he : (traceDistance a T S).toReal = ∑' i, diagonal a (CFC.abs (T - S)) i := by
    unfold traceDistance positiveTrace
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hn _)]
  rw [← CFC.norm_abs (a := T - S)]
  exact SFLean.Full.Entropy.Vendor.QuantumTrace.norm_le_trace a hp (he.symm ▸ hs.hasSum)

/-- Convergence in the extended trace distance implies convergence in operator norm. -/
theorem tendsto_of_traceDistance (a : HilbertBasis ℕ ℂ E) (T : ℕ → E →L[ℂ] E)
    (S : E →L[ℂ] E) (h : Tendsto (fun n => traceDistance a (T n) S) atTop (𝓝 0)) :
    Tendsto T atTop (𝓝 S) := by
  have he : ∀ᶠ n in atTop, traceDistance a (T n) S < ⊤ :=
    h.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))
  have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp h
  simp only [ENNReal.toReal_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [he] with n hn
  exact norm_sub_le_distance a (T n) S (ne_of_lt hn)

omit [CompleteSpace E] in
theorem hasSum_diagonal_rankOne (a : HilbertBasis ℕ ℂ E) (x y : E) :
    HasSum (diagonal a (InnerProductSpace.rankOne ℂ x y)) (inner ℂ y x).re := by
  have h := (a.hasSum_inner_mul_inner y x).mapL Complex.reCLM
  change HasSum (fun i => (inner ℂ y (a i) * inner ℂ (a i) x).re) (inner ℂ y x).re at h
  convert h using 1
  funext i
  simp only [diagonal, InnerProductSpace.rankOne_apply, inner_smul_right]

/-- Expand a finite-rank operator using an orthonormal basis of its range. -/
theorem exists_rankOne_sum (X : E →L[ℂ] E)
    (hX : FiniteDimensional ℂ (LinearMap.range X.toLinearMap)) :
    ∃ k : ℕ, ∃ u v : Fin k → E, X = ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i) := by
  let := hX
  let V := LinearMap.range X.toLinearMap
  let b := stdOrthonormalBasis ℂ V
  refine ⟨Module.finrank ℂ V, (fun i => (b i : E)), (fun i => X.adjoint (b i : E)), ?_⟩
  ext x
  simp only [sum_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.adjoint_inner_left]
  have h := congrArg (fun y : V => (y : E))
    (b.sum_repr' ⟨X x, ⟨x, rfl⟩⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h.symm

omit [CompleteSpace E] in
theorem trace_sum_rankOne (a : HilbertBasis ℕ ℂ E) {k : ℕ} (u v : Fin k → E) :
    trace a (∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) =
      ∑ i, (inner ℂ (v i) (u i)).re := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ => hasSum_diagonal_rankOne a (u i) (v i))
  have hh : HasSum (diagonal a (∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)))
      (∑ i, (inner ℂ (v i) (u i)).re) := by
    convert h using 1
    ext j
    simp only [diagonal, sum_apply, inner_sum, Complex.re_sum]
  exact hh.tsum_eq

omit [CompleteSpace E] in
theorem continuous_trace_mul_sum_rankOne (a : HilbertBasis ℕ ℂ E)
    {k : ℕ} (u v : Fin k → E) :
    Continuous (fun A : E →L[ℂ] E =>
      trace a (A * ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i))) := by
  have he (A : E →L[ℂ] E) :
      trace a (A * ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) =
        ∑ i, (inner ℂ (v i) (A (u i))).re := by
    rw [Finset.mul_sum]
    simp only [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne]
    exact trace_sum_rankOne a (fun i => A (u i)) v
  simp only [he]
  fun_prop

/-- With a fixed finite-rank test, both operator arguments vary continuously in norm. -/
theorem continuous_finiteRankTest (a : HilbertBasis ℕ ℂ E) (X : E →L[ℂ] E)
    (hX : FiniteDimensional ℂ (LinearMap.range X.toLinearMap)) (t : ℝ) :
    Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => finiteRankTest a p.1 p.2 X t) := by
  obtain ⟨k, u, v, he⟩ := exists_rankOne_sum X hX
  have hea : X.adjoint = ∑ i, InnerProductSpace.rankOne ℂ (v i) (u i) := by
    rw [he, map_sum]
    simp only [InnerProductSpace.adjoint_rankOne]
  have hL : Continuous (fun A : E →L[ℂ] E => trace a (A * X)) := by
    rw [he]
    exact continuous_trace_mul_sum_rankOne a u v
  have hR : Continuous (fun A : E →L[ℂ] E => trace a (A * X.adjoint)) := by
    rw [hea]
    exact continuous_trace_mul_sum_rankOne a v u
  have hlinear : Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) =>
      trace a ((p.1 - p.2) * X.adjoint)) := hR.comp (continuous_fst.sub continuous_snd)
  have hfirst : Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) =>
      trace a (X.adjoint * p.1 * X)) := hL.comp (continuous_const.mul continuous_fst)
  have hsecond : Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) =>
      trace a (X * p.2 * X.adjoint)) := hR.comp (continuous_const.mul continuous_snd)
  exact ((continuous_const.mul hlinear).sub hfirst).sub (continuous_const.mul hsecond)

theorem FiniteRankTestContinuityStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.FiniteRankTestContinuityStatement a := by
  intro r s _hr _hs hc X hX t
  have hfirst := tendsto_of_traceDistance a (fun n => (r n).first) s.first hc.1
  have hsecond := tendsto_of_traceDistance a (fun n => (r n).second) s.second hc.2
  have hp := hfirst.prodMk_nhds hsecond
  have ht := (continuous_finiteRankTest a X hX t).tendsto (s.first, s.second)
  have hcomp := ht.comp hp
  exact hcomp

end
end SFLean.Full.W.ENW021

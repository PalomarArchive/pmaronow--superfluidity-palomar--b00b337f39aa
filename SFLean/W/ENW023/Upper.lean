module

public import SFLean.W.ENW023.Regularization

@[expose] public section

namespace SFLean.Full.W.ENW023
noncomputable section
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace
open scoped BigOperators Topology ComplexOrder
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

theorem scaled_entropy_hasSum (p : I → ℝ) {s w : ℝ} (hp : HasSum p 1)
    (hs : HasSum (fun i => Real.negMulLog (p i)) s) :
    HasSum (fun i => Real.negMulLog (w * p i)) (Real.negMulLog w + w * s) := by
  simpa only [mul_one, one_mul, Real.negMulLog_mul, mul_comm (Real.negMulLog w)] using
    (hp.mul_left (Real.negMulLog w)).add (hs.mul_left w)

theorem component_logCap_bound (a : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E)
    (T S : E →L[ℂ] E) (q : J → ℝ) (hT : Density a T) (hF : FiniteEntropy a T)
    (hS : S.IsPositive) (hS1 : S ≤ 1) (hq : ∀ j, 0 ≤ q j)
    (heS : ∀ j, S (c j) = (q j : ℂ) • c j)
    {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) (hle : w • T ≤ S) :
    Summable (fun j => logCapValue ε (q j) * diagonal c T j) ∧
      w * (∑' j, logCapValue ε (q j) * diagonal c T j) ≤
        Real.negMulLog w + w * entropy a T + w * Real.log (1 + ε) := by
  obtain ⟨K, b, p, hp, hpsum, heT⟩ := exists_positive_eigenbasis a hT.1 hT.2
  have hA := logCap_positive hS hS1 hε
  have hswitch := trace_switch b c T (logCap ε S) p (fun j => logCapValue ε (q j))
    hA hp hpsum.summable heT (fun j => logCap_eigen hS hε (hq j) (heS j))
  refine ⟨hswitch.summable, ?_⟩
  rw [hswitch.tsum_eq]
  have hpS := hasSum_entropy_eigenvalues a b hT.1 hT.2 p heT hF.hasSum
  have hright := (scaled_entropy_hasSum p hpsum hpS (w := w)).add
    (hpsum.mul_left (w * Real.log (1 + ε)))
  have hleft := (weighted_diagonal_summable b (logCap ε S) hA p hp hpsum.summable).mul_left w
  have hpoint (i : K) : w * (p i * diagonal b (logCap ε S) i) ≤
      Real.negMulLog (w * p i) + (w * Real.log (1 + ε)) * p i := by
    have hd := diagonal_logCap_le hT.1 hS hw hε hle b p hp heT i
    have hh := mul_le_mul_of_nonneg_left hd (mul_nonneg hw (hp i))
    have hr := scalar_logCap_upper hε (mul_nonneg hw (hp i))
    nlinarith
  have hh := hleft.tsum_le_tsum hpoint hright.summable
  rw [tsum_mul_left, hright.tsum_eq] at hh
  simpa only [mul_one, entropy, trace] using hh

theorem regularized_mixture_bound {k : ℕ} (a : HilbertBasis I ℂ E)
    (c : HilbertBasis J ℂ E) (w : Fin k → ℝ) (T : Fin k → E →L[ℂ] E)
    (hw : ProbabilityWeights w) (hT : ∀ i, Density a (T i) ∧ FiniteEntropy a (T i))
    (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (he : ∀ j, mixture w T (c j) = (q j : ℂ) • c j) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j => q j * logCapValue ε (q j)) ∧
      (∑' j, q j * logCapValue ε (q j)) ≤
        shannon w + ∑ i, w i * entropy a (T i) + Real.log (1 + ε) := by
  have hmix := mixture_density a w T hw (fun i => (hT i).1)
  have hm1 : mixture w T ≤ 1 := by
    have hh := operator_le_trace_smul_id a hmix.1 hmix.2
    norm_num at hh
    exact hh
  have hcomp (i : Fin k) := component_logCap_bound a c (T i) (mixture w T) q
    (hT i).1 (hT i).2 hmix.1 hm1 hq he (hw.1 i) hε
    (component_le_mixture w T hw.1 (fun j => (hT j).1.1) i)
  have hs := hasSum_sum (s := Finset.univ)
    (fun i _ => (hcomp i).1.hasSum.mul_left (w i))
  have heq (j : J) : (∑ i, w i * (logCapValue ε (q j) * diagonal c (T i) j)) =
      q j * logCapValue ε (q j) := by
    rw [← diagonal_eigen c he j, diagonal_mixture, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [heq] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  calc
    _ ≤ ∑ i, (Real.negMulLog (w i) + w i * entropy a (T i) +
        w i * Real.log (1 + ε)) := Finset.sum_le_sum (fun i _ => (hcomp i).2)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hw.2, one_mul]; rfl

theorem logCapValue_limit {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun ε : ℝ => p * logCapValue ε p) (𝓝[>] 0) (𝓝 (Real.negMulLog p)) := by
  by_cases hz : p = 0
  · simp only [hz, zero_mul, Real.negMulLog_zero]
    exact tendsto_const_nhds
  have hp0 : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
  have hc : ContinuousAt (fun ε : ℝ => p * logCapValue ε p) 0 := by
    unfold logCapValue
    fun_prop (disch := positivity)
  convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
  simp [logCapValue, Real.negMulLog, mul_neg]

theorem MixtureEntropyUpperStatement_holds (a : HilbertBasis I ℂ E) :
    SFLean.Full.Entropy.MixtureEntropyUpperStatement a := by
  intro k w T hw hT
  have hmix := mixture_density a w T hw (fun i => (hT i).1)
  obtain ⟨K, c, q, hq, hqsum, he⟩ := exists_positive_eigenbasis a hmix.1 hmix.2
  have hq1 (j : K) : q j ≤ 1 := by
    simpa only [hqsum.tsum_eq] using hqsum.summable.le_tsum j (fun i _ => hq i)
  let C : ℝ := shannon w + ∑ i, w i * entropy a (T i)
  have hfinite (s : Finset K) : ∑ j ∈ s, Real.negMulLog (q j) ≤ C := by
    have hleft : Tendsto (fun ε : ℝ => ∑ j ∈ s, q j * logCapValue ε (q j))
        (𝓝[>] 0) (𝓝 (∑ j ∈ s, Real.negMulLog (q j))) :=
      tendsto_finsetSum s (fun j _ => logCapValue_limit (hq j))
    have hcont : ContinuousAt (fun ε : ℝ => C + Real.log (1 + ε)) 0 := by
      fun_prop (disch := norm_num)
    have hright : Tendsto (fun ε : ℝ => C + Real.log (1 + ε)) (𝓝[>] 0) (𝓝 C) := by
      simpa only [add_zero, Real.log_one] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := hε
    have hbound := regularized_mixture_bound a c w T hw hT q hq he hεp
    have hnonneg (j : K) : 0 ≤ q j * logCapValue ε (q j) := by
      apply mul_nonneg (hq j)
      exact sub_nonneg.mpr (Real.log_le_log (by linarith [hq j])
        (by linarith [hq1 j]))
    exact (hbound.1.sum_le_tsum s (fun j _ => hnonneg j)).trans hbound.2
  have hη : Summable (fun j => Real.negMulLog (q j)) :=
    summable_of_sum_le (fun j => Real.negMulLog_nonneg (hq j) (hq1 j)) hfinite
  have heη (j : K) : entropyOp (mixture w T) (c j) =
      (Real.negMulLog (q j) : ℂ) • c j :=
    entropyOperator_apply_eigenvector hmix.1.isSymmetric (he j)
  have hc : HasSum (diagonal c (entropyOp (mixture w T)))
      (∑' j, Real.negMulLog (q j)) := by
    convert hη.hasSum using 1
    funext j
    exact diagonal_eigen c heη j
  have hpos : (entropyOp (mixture w T)).IsPositive :=
    entropyOperator_positive hmix.1 (norm_le_trace a hmix.1 hmix.2)
  have ha : HasSum (diagonal a (entropyOp (mixture w T)))
      (∑' j, Real.negMulLog (q j)) := hasSum_trace_basis c a hpos hc
  refine ⟨hmix, ha.summable, ?_⟩
  change (∑' j, diagonal a (entropyOp (mixture w T)) j) ≤ C
  rw [ha.tsum_eq]
  exact hη.tsum_le_of_sum_le hfinite

end
end SFLean.Full.W.ENW023

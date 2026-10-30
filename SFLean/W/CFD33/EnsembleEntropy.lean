module

public import SFLean.W.THX002.StateEntropy
public import SFLean.W.AFD29.EntropyTools

@[expose] public section

noncomputable section
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.CFD33
open InnerProductSpace

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I : Type*}

def ensemble (w : ℕ → ℝ) (v : ℕ → E) : E →L[ℂ] E :=
  ∑' k, THW009.weightedRank w v k

theorem ensemble_eigenvector (w : ℕ → ℝ) (v : ℕ → E)
    (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (hn : ∀ k, 0 < w k → ‖v k‖ = 1)
    (ho : ∀ k l, 0 < w k → 0 < w l → k ≠ l → inner ℂ (v k) (v l) = 0)
    {k : ℕ} (hk : 0 < w k) : ensemble w v (v k) = (w k : ℂ) • v k := by
  apply (hasSum_apply (THW009.weightedRank_summable w v hw hs.summable hn).hasSum
    (v k)).unique
  convert hasSum_ite_eq k ((w k : ℂ) • v k) using 1
  funext l
  by_cases hlk : l = k
  · subst l
    simp [THW009.weightedRank, rankOne_apply, inner_self_eq_norm_sq_to_K, hn k hk]
  · by_cases hl : w l = 0
    · simp [THW009.weightedRank, hl, hlk]
    · have hp : 0 < w l := lt_of_le_of_ne (hw l) (Ne.symm hl)
      simp [THW009.weightedRank, rankOne_apply, hlk, ho l k hp hk hlk]

theorem ensemble_density (b : HilbertBasis I ℂ E) (w : ℕ → ℝ) (v : ℕ → E)
    (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (hn : ∀ k, 0 < w k → ‖v k‖ = 1) : Entropy.Density b (ensemble w v) :=
  ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (THW009.weightedRank_positive w v hw),
    THW009.weightedRank_trace b w v hw hs hn⟩

/-- Unordered spectral ensembles have their spectral entropy on every basis. -/
theorem ensemble_entropy_hasSum (a : HilbertBasis I ℂ E) (w : ℕ → ℝ) (v : ℕ → E)
    (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (hn : ∀ k, 0 < w k → ‖v k‖ = 1)
    (ho : ∀ k l, 0 < w k → 0 < w l → k ≠ l → inner ℂ (v k) (v l) = 0)
    {S : ℝ} (hS : HasSum (fun k => Real.negMulLog (w k)) S) :
    HasSum (Entropy.diagonal a (Entropy.entropyOp (ensemble w v))) S := by
  classical
  have hv : Orthonormal ℂ (fun k : {k // 0 < w k} => v k) := by
    refine ⟨fun k => hn k k.property, ?_⟩
    intro k l hkl
    exact ho k l k.property l.property (fun h => hkl (Subtype.ext h))
  obtain ⟨t, b, ht, hb⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let e : {k // 0 < w k} → t := fun k => ⟨v k, ht ⟨k, rfl⟩⟩
  have hbe (k : {k // 0 < w k}) : b (e k) = v k := congrFun hb (e k)
  have hinj : Function.Injective e := by
    intro k l hkl
    exact hv.linearIndependent.injective (congrArg Subtype.val hkl)
  have hzero (l : t) (hl : l ∉ Set.range e) : ensemble w v (b l) = 0 := by
    apply (hasSum_apply (THW009.weightedRank_summable w v hw hs.summable hn).hasSum
      (b l)).unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : E)) 0) using 1
    funext k
    by_cases hk : w k = 0
    · simp [THW009.weightedRank, hk]
    · have hp : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hk)
      have hne : e ⟨k, hp⟩ ≠ l := fun h => hl ⟨⟨k, hp⟩, h⟩
      have hz := b.orthonormal.inner_eq_zero hne
      rw [hbe] at hz
      simp [THW009.weightedRank, rankOne_apply, hz]
  have hA := ensemble_density a w v hw hs hn
  have hd (k : {k // 0 < w k}) :
      Entropy.diagonal b (Entropy.entropyOp (ensemble w v)) (e k) =
        Real.negMulLog (w k) := by
    change (inner ℂ (b (e k)) (Entropy.Vendor.QuantumTrace.entropyOperator
      (ensemble w v) (b (e k)))).re = _
    rw [hbe, Entropy.Vendor.QuantumTrace.entropyOperator_apply_eigenvector
      hA.1.isSymmetric (ensemble_eigenvector w v hw hs hn ho k.property),
      inner_smul_right, inner_self_eq_norm_sq_to_K, hn k k.property]
    simp
  have hdz (l : t) (hl : l ∉ Set.range e) :
      Entropy.diagonal b (Entropy.entropyOp (ensemble w v)) l = 0 := by
    have he : ensemble w v (b l) = ((0 : ℝ) : ℂ) • b l := by simpa using hzero l hl
    change (inner ℂ (b l) (Entropy.Vendor.QuantumTrace.entropyOperator
      (ensemble w v) (b l))).re = 0
    rw [Entropy.Vendor.QuantumTrace.entropyOperator_apply_eigenvector hA.1.isSymmetric he]
    simp
  have hsub : HasSum (fun k : {k // 0 < w k} => Real.negMulLog (w k)) S := by
    apply (hasSum_subtype_iff_of_support_subset (s := {k | 0 < w k}) ?_).mpr hS
    intro k hk
    by_contra hn
    have hz : w k = 0 := le_antisymm (le_of_not_gt hn) (hw k)
    exact hk (by simp [hz])
  have hsum : HasSum (Entropy.diagonal b (Entropy.entropyOp (ensemble w v))) S := by
    apply (hinj.hasSum_iff hdz).mp
    simpa only [Function.comp_def, hd] using hsub
  exact Entropy.Vendor.QuantumTrace.hasSum_trace_basis b a
    (Entropy.Vendor.QuantumTrace.entropyOperator_positive hA.1
      (Entropy.Vendor.QuantumTrace.norm_le_trace a hA.1 hA.2)) hsum

/-- The trace identity also applies to unnormalized vectors. -/
theorem ensemble_trace_mass (a : HilbertBasis I ℂ E) (w : ℕ → ℝ) (v : ℕ → E)
    (hw : ∀ k, 0 ≤ w k) (hr : Summable (THW009.weightedRank w v))
    {s : ℝ} (hs : HasSum (fun k => w k * ‖v k‖ ^ 2) s) :
    HasSum (Entropy.diagonal a (ensemble w v)) s := by
  have hrow (k : ℕ) : HasSum (fun i => w k * ‖inner ℂ (a i) (v k)‖ ^ 2)
      (w k * ‖v k‖ ^ 2) := (OAI.HardSphere.Density.parseval a (v k)).mul_left (w k)
  have hprod : Summable (fun z : ℕ × I => w z.1 * ‖inner ℂ (a z.2) (v z.1)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (hw z.1) (sq_nonneg _))).mpr
    refine ⟨fun k => (hrow k).summable, ?_⟩
    simpa only [(hrow _).tsum_eq] using hs.summable
  have htotal : (∑' i, ∑' k, w k * ‖inner ℂ (a i) (v k)‖ ^ 2) = s :=
    hprod.tsum_comm.trans (by simpa only [(hrow _).tsum_eq] using hs.tsum_eq)
  have hout := htotal ▸ hprod.prod_symm.prod.hasSum
  exact hout.congr_fun (fun i => (THW009.weightedRank_diagonal_hasSum w v hr (a i)).tsum_eq.symm)

theorem sandwich_ensemble (C : E →L[ℂ] F) (w : ℕ → ℝ) (v : ℕ → E)
    (hr : Summable (THW009.weightedRank w v)) :
    C ∘L ensemble w v ∘L C.adjoint = ensemble w (fun k => C (v k)) := by
  let A : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) :=
    (ContinuousLinearMap.compL ℂ F E F C).comp
      ((ContinuousLinearMap.compL ℂ F E E).flip C.adjoint)
  have ht := A.hasSum hr.hasSum
  have he (k : ℕ) : A (THW009.weightedRank w v k) =
      THW009.weightedRank w (fun k => C (v k)) k := by
    simp [A, THW009.weightedRank, InnerProductSpace.comp_rankOne,
      InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint]
  exact (ht.congr_fun (fun k => (he k).symm)).tsum_eq.symm

end SFLean.Full.W.CFD33

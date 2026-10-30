module

public import SFLean.Full.Thermal.Sandwich.Compression
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

/-! Power traces from zero-padded resolutions, with arbitrary kernel dimension. -/
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX010

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem resolution_vector_zero {T : H →L[ℂ] H} {v : ℕ → H} {x : ℕ → ℝ}
    (hr : Resolution T v x) {i : ℕ} (hi : x i = 0) : v i = 0 := by
  apply norm_eq_zero.mp
  simpa [hi] using hr.2.2.1 i

omit [CompleteSpace H] in
theorem resolution_orthonormal {T : H →L[ℂ] H} {v : ℕ → H} {x : ℕ → ℝ}
    (hr : Resolution T v x) :
    Orthonormal ℂ (fun i : {i : ℕ // x i ≠ 0} => v i) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simpa [i.property] using hr.2.2.1 i
  · exact hr.2.2.2.1 i j (fun h => hij (Subtype.ext h))

omit [CompleteSpace H] in
theorem resolution_eigenvector {T : H →L[ℂ] H} {v : ℕ → H} {x : ℕ → ℝ}
    (hr : Resolution T v x) (k : ℕ) : T (v k) = (x k : ℂ) • v k := by
  classical
  rw [← (hr.2.2.2.2 (v k)).tsum_eq, tsum_eq_single k]
  · by_cases hk : x k = 0
    · simp [hk]
    · simp [inner_self_eq_norm_sq_to_K, hr.2.2.1 k, hk]
  · intro i hik
    simp [hr.2.2.2.1 i k hik]

theorem rpow_apply_eigenvector {T : H →L[ℂ] H} (hT : T.IsPositive)
    {f : H} {t : ℝ} (he : T f = (t : ℂ) • f) {q : ℝ} (hq : 0 < q) :
    CFC.rpow T q f = ((t ^ q : ℝ) : ℂ) • f := by
  change (T ^ q) f = _
  rw [CFC.rpow_eq_cfc_real (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT),
    cfc_real_eq_complex _ hT.isSymmetric.isSelfAdjoint]
  have hc : Continuous (fun z : ℂ => ((z.re ^ q : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hq.le).comp
      Complex.continuous_re)
  simpa only [Complex.ofReal_re] using
    SFLean.Full.Entropy.Vendor.QuantumTrace.cfc_apply_eigenvector
      hT.isSymmetric he _ hc.continuousOn

/-- Extend the nonzero resolution vectors by vectors killed by the operator. -/
theorem resolution_basis_extension {T : H →L[ℂ] H} {v : ℕ → H} {x : ℕ → ℝ}
    (hr : Resolution T v x) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H)
      (e : {i : ℕ // x i ≠ 0} ↪ w),
      (∀ i, b (e i) = v i) ∧ (∀ j, j ∉ Set.range e → T (b j) = 0) := by
  classical
  let u : {i : ℕ // x i ≠ 0} → H := fun i => v i
  have hu : Orthonormal ℂ u := resolution_orthonormal hr
  obtain ⟨w, b, hw, hb⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  let e : {i : ℕ // x i ≠ 0} ↪ w :=
    ⟨fun i => ⟨u i, hw ⟨i, rfl⟩⟩,
      fun i j hij => hu.linearIndependent.injective (congrArg Subtype.val hij)⟩
  have he (i) : b (e i) = v i := congrFun hb (e i)
  refine ⟨w, b, e, he, ?_⟩
  intro j hj
  rw [← (hr.2.2.2.2 (b j)).tsum_eq]
  have hz : ∀ i, ((x i : ℂ) * inner ℂ (v i) (b j)) • v i = 0 := by
    intro i
    by_cases hi : x i = 0
    · simp [hi]
    · have hne : e ⟨i, hi⟩ ≠ j := fun h => hj ⟨⟨i, hi⟩, h⟩
      have hz := b.orthonormal.inner_eq_zero hne
      rw [he] at hz
      simp [hz]
  simp only [hz, tsum_zero]

/-- The positive real power sum equals the trace in every Hilbert basis when finite. -/
theorem ResolutionPowerTraceStatement_holds (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.ResolutionPowerTraceStatement a := by
  classical
  intro T v x hT hr q hq
  obtain ⟨w, b, e, he, hker⟩ := resolution_basis_extension hr
  have hdiag (i : {i : ℕ // x i ≠ 0}) :
      diagonal b (CFC.rpow T q) (e i) = (x i) ^ q := by
    dsimp only [diagonal]
    rw [he, rpow_apply_eigenvector hT (resolution_eigenvector hr i) hq,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [hr.2.2.1 i, i.property]
  have hzero (j : w) (hj : j ∉ Set.range e) :
      diagonal b (CFC.rpow T q) j = 0 := by
    have ht : T (b j) = ((0 : ℝ) : ℂ) • b j := by simpa using hker j hj
    dsimp only [diagonal]
    rw [rpow_apply_eigenvector hT ht hq]
    simp [Real.zero_rpow hq.ne']
  have hsum (s : ℝ) : HasSum (diagonal b (CFC.rpow T q)) s ↔
      HasSum (fun i => (x i) ^ q) s := by
    calc
      HasSum (diagonal b (CFC.rpow T q)) s ↔
          HasSum (fun i : {i : ℕ // x i ≠ 0} =>
            diagonal b (CFC.rpow T q) (e i)) s :=
        (e.injective.hasSum_iff hzero).symm
      _ ↔ HasSum (fun i : {i : ℕ // x i ≠ 0} => (x i) ^ q) s := by
        simp only [hdiag]
      _ ↔ HasSum (fun i => (x i) ^ q) s := by
        apply Function.Injective.hasSum_iff
          (g := fun i : {i : ℕ // x i ≠ 0} => (i : ℕ))
          (f := fun i : ℕ => (x i) ^ q) Subtype.coe_injective
        intro i hi
        have hx : x i = 0 := by
          by_contra hn
          exact hi ⟨⟨i, hn⟩, rfl⟩
        simp [hx, Real.zero_rpow hq.ne']
  have hp : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have hsumA (s : ℝ) : HasSum (diagonal a (CFC.rpow T q)) s ↔
      HasSum (fun i => (x i) ^ q) s := by
    refine Iff.trans ?_ (hsum s)
    constructor <;> intro hs
    · exact SFLean.Full.Entropy.Vendor.QuantumTrace.hasSum_trace_basis a b hp hs
    · exact SFLean.Full.Entropy.Vendor.QuantumTrace.hasSum_trace_basis b a hp hs
  refine ⟨?_, ?_⟩
  · exact exists_congr hsumA
  · intro hs
    exact ((hsumA _).mp hs.hasSum).tsum_eq.symm

end SFLean.Full.W.SDX010

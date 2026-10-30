module

public import SFLean.Full.Entropy.Spectra
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.W.ENW028

noncomputable section

open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

omit [CompleteSpace E] in
theorem resolution_eigenvector {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (i : ℕ) : T (v i) = (p i : ℂ) • v i := by
  have hh : HasSum (fun j => ((p j : ℂ) * inner ℂ (v j) (v i)) • v j)
      ((p i : ℂ) • v i) := by
    convert hasSum_ite_eq i ((p i : ℂ) • v i) using 1
    funext j
    by_cases hji : j = i
    · subst j
      by_cases hp : p i = 0
      · simp [hp]
      · simp [inner_self_eq_norm_sq_to_K, h.2.2.1 i, hp]
    · simp [hji, h.2.2.2.1 j i hji]
  exact (h.2.2.2.2 (v i)).unique hh

omit [CompleteSpace E] in
theorem resolution_orthonormal {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) :
    Orthonormal ℂ (fun i : {i // p i ≠ 0} => v i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    simp [inner_self_eq_norm_sq_to_K, h.2.2.1 i, i.property]
  · have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    simp [hij, h.2.2.2.1 i j hne]

/-- Transfer a finite positive trace to a spectral family, with the kernel explicit. -/
theorem resolution_hasSum (a : HilbertBasis I ℂ E)
    {T U : E →L[ℂ] E} {v : ℕ → E} {p q : ℕ → ℝ} {τ : ℝ}
    (h : SpectralResolution T v p) (hU : U.IsPositive)
    (ht : HasSum (diagonal a U) τ)
    (he : ∀ i, U (v i) = (q i : ℂ) • v i)
    (hz : ∀ i, p i = 0 → q i = 0)
    (hk : ∀ x, T x = 0 → U x = 0) : HasSum q τ := by
  classical
  obtain ⟨w, b, hw, hb⟩ :=
    (resolution_orthonormal h).toSubtypeRange.exists_hilbertBasis_extension
  let e : {i // p i ≠ 0} → w := fun i => ⟨v i, hw ⟨i, rfl⟩⟩
  have hbe (i : {i // p i ≠ 0}) : b (e i) = v i := congrFun hb (e i)
  have hinj : Function.Injective e := by
    intro i j hij
    apply (resolution_orthonormal h).linearIndependent.injective
    exact congrArg Subtype.val hij
  have hzero (j : w) (hj : j ∉ Set.range e) : U (b j) = 0 := by
    apply hk
    apply (h.2.2.2.2 (b j)).unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : E)) 0) using 1
    funext i
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hij : e ⟨i, hpi⟩ ≠ j := fun hh => hj ⟨⟨i, hpi⟩, hh⟩
      have ho := b.orthonormal.inner_eq_zero hij
      rw [hbe] at ho
      simp [ho]
  have hdiag (i : {i // p i ≠ 0}) : diagonal b U (e i) = q i := by
    rw [diagonal, hbe, he, inner_smul_right, inner_self_eq_norm_sq_to_K, h.2.2.1 i]
    simp [i.property]
  have hbtrace : HasSum (diagonal b U) τ :=
    Vendor.QuantumTrace.hasSum_trace_basis a b hU ht
  have hsub : HasSum (fun i : {i // p i ≠ 0} => q i) τ := by
    have hh : HasSum (fun i => diagonal b U (e i)) τ :=
      (hinj.hasSum_iff (fun j hj => by simp [diagonal, hzero j hj])).mpr hbtrace
    simpa only [hdiag] using hh
  have hsupp : Function.support q ⊆ {i | p i ≠ 0} := by
    intro i hi hpi
    exact hi (hz i hpi)
  exact (hasSum_subtype_iff_of_support_subset hsupp).mp hsub

theorem SpectralEntropyTraceStatement_holds (a : HilbertBasis I ℂ E) :
    SFLean.Full.Entropy.SpectralEntropyTraceStatement a := by
  intro T hT hS v p h
  constructor
  · exact resolution_hasSum a h hT.1 hT.2 (resolution_eigenvector h)
      (fun _ hi => hi) (fun _ hx => hx)
  · have hpos : (entropyOp T).IsPositive :=
      Vendor.QuantumTrace.entropyOperator_positive hT.1
        (Vendor.QuantumTrace.norm_le_trace a hT.1 hT.2)
    apply resolution_hasSum a h hpos hS.hasSum
    · intro i
      exact Vendor.QuantumTrace.entropyOperator_apply_eigenvector hT.1.isSymmetric
        (resolution_eigenvector h i)
    · intro i hi
      simp [hi]
    · intro x hx
      have he : T x = ((0 : ℝ) : ℂ) • x := by simpa using hx
      have hh := Vendor.QuantumTrace.entropyOperator_apply_eigenvector hT.1.isSymmetric he
      change Vendor.QuantumTrace.entropyOperator T x = 0
      simpa only [Real.negMulLog_zero, Complex.ofReal_zero, zero_smul] using hh

end

end SFLean.Full.W.ENW028

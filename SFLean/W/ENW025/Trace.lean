module

public import SFLean.Full.Entropy.Sectors

@[expose] public section

namespace SFLean.Full.W.ENW025
noncomputable section
open scoped BigOperators Topology ComplexOrder
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

theorem basis_norm_adjoint (a : HilbertBasis I ℂ E) (B : E →L[ℂ] E) :
    (∑' i, ENNReal.ofReal (‖B (a i)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖B.adjoint (a i)‖ ^ 2) := by
  calc
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (a j) (B (a i))‖ ^ 2) := by
      simp only [Vendor.QuantumTrace.basis_tsum_enorm_sq]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (a j) (B (a i))‖ ^ 2) :=
      ENNReal.tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (a i) (B.adjoint (a j))‖ ^ 2) := by
      congr 1; ext j
      congr 1; ext i
      rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
    _ = _ := by simp only [Vendor.QuantumTrace.basis_tsum_enorm_sq]

theorem sector_positive {k : ℕ} {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : T.IsPositive) (i : Fin k) :
    (P i * T * P i).IsPositive := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    (hP.1 i).1] using hT.adjoint_conj (P i)

theorem sector_norm_sum {k : ℕ} {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    (x : E) : ∑ i, ‖P i x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hi (i : Fin k) : P i (P i x) = P i x :=
    congrArg (fun A : E →L[ℂ] E => A x) (hP.1 i).2
  have hs (i : Fin k) : (P i).IsSymmetric :=
    (show IsSelfAdjoint (P i) from (hP.1 i).1).isSymmetric
  calc
    _ = ∑ i, (inner ℂ (P i x) x).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hh := hs i (P i x) x
      change inner ℂ (P i (P i x)) x = inner ℂ (P i x) (P i x) at hh
      rw [hi] at hh
      exact congrArg Complex.re hh.symm
    _ = (inner ℂ ((∑ i, P i) x) x).re := by
      simp only [sum_apply, sum_inner, Complex.re_sum]
    _ = _ := by simp [hP.2.2, ← Complex.ofReal_pow]

theorem positiveTrace_compression (a : HilbertBasis I ℂ E)
    {T Q : E →L[ℂ] E} (hT : T.IsPositive) (hQ : Q.adjoint = Q) :
    positiveTrace a (Q * T * Q) =
      ∑' j, ENNReal.ofReal (‖Q (CFC.sqrt T (a j))‖ ^ 2) := by
  have hs : (CFC.sqrt T).adjoint = CFC.sqrt T :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint
  calc
    _ = ∑' i, ENNReal.ofReal (‖CFC.sqrt T (Q (a i))‖ ^ 2) := by
      apply tsum_congr
      intro i
      simp only [diagonal, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left Q, hQ,
        Vendor.QuantumTrace.sqrt_inner_eq hT]
    _ = _ := by
      convert basis_norm_adjoint a (CFC.sqrt T ∘L Q) using 1 <;>
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp, hQ, hs]

theorem positiveTrace_pinch (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : T.IsPositive) :
    (∑ i, positiveTrace a (P i * T * P i)) = positiveTrace a T := by
  simp_rw [positiveTrace_compression a hT (hP.1 _).1]
  rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
  simp_rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    sector_norm_sum hP]
  simp only [positiveTrace, diagonal, Vendor.QuantumTrace.sqrt_inner_eq hT]

omit [CompleteSpace E] in
theorem diagonal_real_smul (a : HilbertBasis I ℂ E) (A : E →L[ℂ] E)
    (r : ℝ) (j : I) : diagonal a (r • A) j = r * diagonal a A j := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A]
  change (inner ℂ (a j) ((r : ℂ) • A (a j))).re = _
  rw [inner_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    diagonal]

omit [CompleteSpace E] in
theorem diagonal_sum (a : HilbertBasis I ℂ E) {k : ℕ}
    (A : Fin k → E →L[ℂ] E) (j : I) :
    diagonal a (∑ i, A i) j = ∑ i, diagonal a (A i) j := by
  simp only [diagonal, sum_apply, inner_sum, Complex.re_sum]

omit [CompleteSpace E] in
theorem positiveTrace_of_hasSum (a : HilbertBasis I ℂ E) {A : E →L[ℂ] E}
    (hA : A.IsPositive) {t : ℝ} (ht : HasSum (diagonal a A) t) :
    positiveTrace a A = ENNReal.ofReal t := by
  have hn (j : I) : 0 ≤ diagonal a A j := hA.re_inner_nonneg_right (a j)
  rw [positiveTrace, ← ENNReal.ofReal_tsum_of_nonneg
    hn ht.summable, ht.tsum_eq]

omit [CompleteSpace E] in
theorem hasSum_of_positiveTrace (a : HilbertBasis I ℂ E) {A : E →L[ℂ] E}
    (hA : A.IsPositive) (ht : positiveTrace a A ≠ ⊤) :
    HasSum (diagonal a A) (positiveTrace a A).toReal := by
  have hn (j : I) : 0 ≤ diagonal a A j := hA.re_inner_nonneg_right (a j)
  have hh := ENNReal.hasSum_toReal ht
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hh
  simpa only [positiveTrace, ENNReal.toReal_ofReal (hn _)] using hh

omit [CompleteSpace E] in
theorem trace_toReal (a : HilbertBasis I ℂ E) {A : E →L[ℂ] E}
    (hA : A.IsPositive) (ht : positiveTrace a A ≠ ⊤) :
    trace a A = (positiveTrace a A).toReal := (hasSum_of_positiveTrace a hA ht).tsum_eq

theorem sector_trace_finite (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (i : Fin k) :
    positiveTrace a (P i * T * P i) ≠ ⊤ := by
  have he := (positiveTrace_pinch a hP hT.1).trans (positiveTrace_of_hasSum a hT.1 hT.2)
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (1 : ℝ)))
  rw [← he]
  exact Finset.single_le_sum (f := fun j : Fin k => positiveTrace a (P j * T * P j))
    (fun j _ => bot_le) (Finset.mem_univ i)

theorem sector_weights (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) : ProbabilityWeights (sectorWeight a P T) := by
  have hf := sector_trace_finite a hP hT
  have he := (positiveTrace_pinch a hP hT.1).trans (positiveTrace_of_hasSum a hT.1 hT.2)
  refine ⟨?_, ?_⟩
  · intro i
    exact tsum_nonneg (fun j => (sector_positive hP hT.1 i).re_inner_nonneg_right (a j))
  · simp_rw [sectorWeight, trace_toReal a (sector_positive hP hT.1 _) (hf _)]
    rw [← ENNReal.toReal_sum (fun i _ => hf i), he, ENNReal.toReal_ofReal zero_le_one]

theorem pinch_density (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) : Density a (pinch P T) := by
  refine ⟨ContinuousLinearMap.isPositive_sum _ (fun i _ => sector_positive hP hT.1 i), ?_⟩
  have hh := hasSum_sum (s := Finset.univ)
    (fun i _ => (hasSum_of_positiveTrace a (sector_positive hP hT.1 i)
      (sector_trace_finite a hP hT i)))
  have hw := (sector_weights a hP hT).2
  simp_rw [sectorWeight, trace_toReal a (sector_positive hP hT.1 _)
    (sector_trace_finite a hP hT _)] at hw
  rw [pinch, funext (diagonal_sum a _)]
  simpa only [hw] using hh

theorem sector_density (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (i : Fin k)
    (hi : 0 < sectorWeight a P T i) : Density a (sectorState a P T i) := by
  refine ⟨?_, ?_⟩
  · rw [sectorState, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (sector_positive hP hT.1 i).smul_of_nonneg (by simpa using inv_nonneg.mpr hi.le)
  · have hh := (hasSum_of_positiveTrace a (sector_positive hP hT.1 i)
      (sector_trace_finite a hP hT i))
    rw [← trace_toReal a (sector_positive hP hT.1 i) (sector_trace_finite a hP hT i)] at hh
    have hn := hh.mul_left (sectorWeight a P T i)⁻¹
    change HasSum _ ((sectorWeight a P T i)⁻¹ * sectorWeight a P T i) at hn
    rw [inv_mul_cancel₀ hi.ne'] at hn
    rw [sectorState, funext (diagonal_real_smul a _ _)]
    exact hn

theorem sector_eq_zero (a : HilbertBasis I ℂ E) {k : ℕ}
    {P : Fin k → E →L[ℂ] E} (hP : OrthogonalSectors P)
    {T : E →L[ℂ] E} (hT : Density a T) (i : Fin k)
    (hi : sectorWeight a P T i = 0) : P i * T * P i = 0 := by
  have hh := (hasSum_of_positiveTrace a (sector_positive hP hT.1 i)
    (sector_trace_finite a hP hT i))
  rw [← trace_toReal a (sector_positive hP hT.1 i) (sector_trace_finite a hP hT i)] at hh
  change HasSum _ (sectorWeight a P T i) at hh
  rw [hi] at hh
  exact norm_le_zero_iff.mp (Vendor.QuantumTrace.norm_le_trace a (sector_positive hP hT.1 i) hh)

end
end SFLean.Full.W.ENW025

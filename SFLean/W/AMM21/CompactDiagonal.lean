module

public import SFLean.Full.Entropy.Vendor.SpectralGibbs
public import SFLean.Full.Entropy.Vendor.CompactSpectral

@[expose] public section

noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM21
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem basisDiagonal_norm_bound (b : HilbertBasis I ℂ H) (p : I → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) (C : ℝ)
    (hC : 0 ≤ C) (hp : ∀ i, ‖(p i : ℂ)‖ ≤ C) :
    ‖basisDiagonal b p hb‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖b.repr.symm (diagonalMap _ hb (b.repr x))‖ ≤ C * ‖x‖
  rw [b.repr.symm.norm_map]
  calc
    _ ≤ ‖diagonalMap _ hb‖ * ‖b.repr x‖ := (diagonalMap _ hb).le_opNorm _
    _ ≤ C * ‖x‖ := by
      rw [b.repr.norm_map]
      exact mul_le_mul_of_nonneg_right (diagonalMap_norm_le _ hb hC hp) (norm_nonneg _)

omit [CompleteSpace H] in
theorem basisDiagonal_denseRange (b : HilbertBasis I ℂ H) (p : I → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) (hp : ∀ i, p i ≠ 0) :
    DenseRange (basisDiagonal b p hb) := by
  have hsp : Submodule.span ℂ (range b) ≤ (basisDiagonal b p hb).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(p i : ℂ)⁻¹ • b i, ?_⟩
    simp only [map_smul]
    change (p i : ℂ)⁻¹ • basisDiagonal b p hb (b i) = b i
    rw [basisDiagonal_eigen b p hb i, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hp i), one_smul]
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono hsp

theorem basisDiagonal_compact (b : HilbertBasis I ℂ H) (p : I → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C)
    (hp : Tendsto p cofinite (𝓝 0)) : IsCompactOperator (basisDiagonal b p hb) := by
  classical
  let D := basisDiagonal b p hb
  have hlim : Tendsto (fun s : Finset I => basisApprox b D s) atTop (𝓝 D) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ i in cofinite, |p i| < ε / 2 := by
      simpa only [norm_zero, Real.norm_eq_abs] using
        hp.norm.eventually (gt_mem_nhds (by simpa using half_pos hε))
    have hf : {i | ε / 2 ≤ |p i|}.Finite := by
      simpa only [not_lt] using eventually_cofinite.mp hev
    refine ⟨hf.toFinset, fun s hs => ?_⟩
    let q : I → ℝ := fun i => if i ∈ s then 0 else p i
    have hq (i : I) : ‖(q i : ℂ)‖ ≤ ε / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hi : i ∈ s
      · simp only [q, ite_eq_left hi, abs_zero]
        exact (half_pos hε).le
      · have hni : i ∉ hf.toFinset := fun hh => hi (hs hh)
        have hh : |p i| < ε / 2 := by simpa only [Finite.mem_toFinset, mem_ofPred_eq, not_le] using hni
        simpa only [q, ite_eq_right hi] using hh.le
    have hdiff : D - basisApprox b D s = basisDiagonal b q ⟨ε / 2, hq⟩ := by
      apply ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
      rintro _ ⟨i, rfl⟩
      rw [sub_apply, basisApprox_apply_basis, basisDiagonal_eigen]
      rw [basisDiagonal_eigen b q ⟨ε / 2, hq⟩ i]
      by_cases hi : i ∈ s <;> simp [q, hi]
    rw [dist_eq_norm, norm_sub_rev, hdiff]
    exact (basisDiagonal_norm_bound b q _ _ (half_pos hε).le hq).trans_lt (half_lt_self hε)
  exact isCompactOperator_of_tendsto hlim
    (Eventually.of_forall fun s => basisApprox_isCompactOperator b D s)

end SFLean.Full.W.AMM21

module

public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import SFLean.W.THW005.FormDomain
public import SFLean.W.THW005.FormPair
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW005

open SFLean.Full.Thermal.Energy

theorem FormLinearityStatement_holds : FormLinearityStatement := by
  intro g r j O b
  exact ⟨domainSubmodule g r j O b, rfl⟩

theorem PotentialIntegrabilityStatement_holds : PotentialIntegrabilityStatement := by
  intro g j W hW u
  exact potential_integrable hW u

theorem FieldPairIntegrabilityStatement_holds : FieldPairIntegrabilityStatement := by
  intro g j W hW u v
  exact fieldPair_integrable hW v u

lemma scalar_sum {ι : Type*} [Fintype ι] {g : Geometry} {j : ℕ}
    (c : ι → ℂ) (v : ι → Jet g j) :
    (∑ i, c i • v i).1 = ∑ i, c i • (v i).1 := by
  exact map_sum (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)) _ _

lemma orthonormal_scalar_sum_norm_sq {ι : Type*} [Fintype ι]
    {g : Geometry} {j : ℕ} {v : ι → Jet g j}
    (hv : Orthonormal ℂ (fun i => (v i).1)) (c : ι → ℂ) :
    ‖(∑ i, c i • v i).1‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [scalar_sum, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    RCLike.re_eq_complex_re]
  have h := hv.inner_sum c c Finset.univ
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hr

lemma finite_eigen_sum_energy {ι : Type*} [Fintype ι]
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i)) (c : ι → ℂ) :
    fieldEnergy W (∑ i, c i • v i) = ∑ i, a i * ‖c i‖ ^ 2 := by
  let u : Jet g j := ∑ i, c i • v i
  have hu : u ∈ formDomain g r j univ true :=
    (domainSubmodule g r j univ true).sum_mem fun i _ =>
      (domainSubmodule g r j univ true).smul_mem (c i) (he i).1
  have hc : formPair W u u = ∑ i, (a i : ℂ) * (‖c i‖ ^ 2 : ℝ) := by
    dsimp only [u] at ⊢
    rw [formPair_sum_right hW]
    apply Finset.sum_congr rfl
    intro i _
    rw [formPair_smul_right, (he i).2 _ hu, scalar_sum,
      hv.inner_left_fintype c i]
    rw [mul_left_comm, RCLike.mul_conj]
    push_cast
    rfl
  rw [formPair_self] at hc
  have hr := congrArg Complex.re hc
  simpa only [u, Complex.ofReal_re, map_sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hr

lemma finite_eigen_sum_energy_le {ι : Type*} [Fintype ι]
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i))
    (c : ι → ℂ) {A : ℝ} (hA : ∀ i, a i ≤ A) :
    fieldEnergy W (∑ i, c i • v i) ≤ A * ‖(∑ i, c i • v i).1‖ ^ 2 := by
  rw [finite_eigen_sum_energy hW hv he c, orthonormal_scalar_sum_norm_sq hv c,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hA i) (sq_nonneg _)

lemma eigen_span_levelSup_le {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {v : ℕ → Jet g j} {a : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i))
    (ha : Monotone a) (k : ℕ) :
    levelSup (fieldEnergy W) (Submodule.span ℂ (range (fun i : Fin (k+1) => v i))) ≤
      (a k : EReal) := by
  apply sSup_le
  rintro z ⟨u, hu, hnorm, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  have hon : Orthonormal ℂ (fun i : Fin (k+1) => (v i).1) :=
    hv.comp _ Fin.val_injective
  have h := finite_eigen_sum_energy_le hW hon (fun i => he i) c
    (fun i => ha (by omega : i.val ≤ k))
  rw [hnorm, one_pow, mul_one] at h
  exact_mod_cast h

theorem minmax_upper_of_ordered_weak_eigenvectors
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {v : ℕ → Jet g j} {a : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i))
    (ha : Monotone a) (k : ℕ) :
    spectralLevel g r j W k ≤ (a k : EReal) := by
  let E := Submodule.span ℂ (range (fun i : Fin (k+1) => v i))
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ
    (finite_range (fun i : Fin (k+1) => v i))
  have hli : LinearIndependent ℂ (fun i : Fin (k+1) => v i) :=
    LinearIndependent.of_comp (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j))
      (hv.comp _ Fin.val_injective).linearIndependent
  have hdim : Module.finrank ℂ E = k+1 := by
    simpa [E] using finrank_span_eq_card hli
  have hsub : (E : Set (Jet g j)) ⊆ formDomain g r j univ true := by
    change E ≤ domainSubmodule g r j univ true
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (he i).1
  have hmin : spectralLevel g r j W k ≤ levelSup (fieldEnergy W) E := by
    apply sInf_le
    exact ⟨E, inferInstance, hdim, hsub, rfl⟩
  exact hmin.trans (eigen_span_levelSup_le hW hv he ha k)

theorem spectralLevel_le_of_weakEigenbasis (p : Parameters)
    (e : SpectralWitness p.geometry) (h : WeakEigenbasisStatement p e)
    {j : ℕ} (hj : 0 < j) (hne : nonzeroSector p.geometry (radius p) j)
    {W : Point → ℝ} (hW : boundedField W) (k : ℕ) :
    spectralLevel p.geometry (radius p) j W k ≤ (e.value j W k : EReal) := by
  obtain ⟨ha, _, hv, _, he⟩ := h j hj hne W hW
  exact minmax_upper_of_ordered_weak_eigenvectors hW hv he ha k

theorem spectralLevel_ne_top_of_weakEigenbasis (p : Parameters)
    (e : SpectralWitness p.geometry) (h : WeakEigenbasisStatement p e)
    {j : ℕ} (hj : 0 < j) (hne : nonzeroSector p.geometry (radius p) j)
    {W : Point → ℝ} (hW : boundedField W) (k : ℕ) :
    spectralLevel p.geometry (radius p) j W k ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by simp) (spectralLevel_le_of_weakEigenbasis p e h hj hne hW k)

end SFLean.Full.W.THW005

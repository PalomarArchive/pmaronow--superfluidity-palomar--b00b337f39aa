module

public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0; see LICENSE in this directory.
Provenance: openai/math, commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Source: OAI/Analysis/QuantumTrace/Basic.lean, lines 752–836, 1360–1384, 1386–1494.
Port: namespace relocation, restricted imports, dependency pruning and file splitting.
-/

namespace SFLean.Full.Entropy.Vendor.QuantumTrace
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal Topology
section


open Filter Topology
open scoped Classical
variable {ι : Type*}
abbrev SequenceHilbert (ι : Type*) : Type _ := ↥(lp (fun _ : ι => ℂ) 2)

def diagonalMap (a : ι → ℂ) (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    SequenceHilbert ι →L[ℂ] SequenceHilbert ι := by
  let C := |ha.choose|
  have hC : 0 ≤ C := abs_nonneg _
  have hab (i : ι) : ‖a i‖ ≤ C := (ha.choose_spec i).trans (le_abs_self _)
  let f : SequenceHilbert ι →ₗ[ℂ] SequenceHilbert ι :=
    { toFun := fun x => ⟨fun i => a i*x i, ((lp.memℓp x).norm.const_mul C).mono (by
        intro i
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hab i) (norm_nonneg _))⟩
      map_add' := by intro x y; ext i; exact mul_add _ _ _
      map_smul' := by intro c x; ext i; exact mul_left_comm _ _ _ }
  refine f.mkContinuous C (fun x => ?_)
  have h := lp.norm_mono (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
    (x := f x) (y := (C : ℂ) • x) (fun i => by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hab i) (norm_nonneg _))
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using h

@[simp] theorem diagonalMap_apply (a : ι → ℂ) (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C)
    (x : SequenceHilbert ι) (i : ι) : diagonalMap a ha x i = a i*x i := rfl

theorem diagonalMap_norm_le (a : ι → ℂ) (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hab : ∀ i, ‖a i‖ ≤ C) : ‖diagonalMap a ha‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have h := lp.norm_mono (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
    (x := diagonalMap a ha x) (y := (C : ℂ) • x) (fun i => by
      simp only [diagonalMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hab i) (norm_nonneg _))
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using h

theorem diagonalMap_injective (a : ι → ℂ) (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C)
    (hn : ∀ i, a i ≠ 0) : Function.Injective (diagonalMap a ha) := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (hn i) (congrArg (fun z : SequenceHilbert ι => z i) h)

theorem diagonalMap_single [DecidableEq ι] (a : ι → ℂ) (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C)
    (i : ι) (z : ℂ) : diagonalMap a ha (lp.single 2 i z) = lp.single 2 i (a i*z) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem diagonalMap_symmetric (a : ι → ℝ) (ha : ∃ C : ℝ, ∀ i, ‖(a i : ℂ)‖ ≤ C) :
    (diagonalMap (fun i => (a i : ℂ)) ha).IsSymmetric := by
  intro x y
  change (∑' i, inner ℂ (((a i : ℂ)*x i)) (y i)) =
    ∑' i, inner ℂ (x i) ((a i : ℂ)*y i)
  congr 1
  funext i
  change inner ℂ ((a i : ℂ) • x i) (y i) = inner ℂ (x i) ((a i : ℂ) • y i)
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem diagonalMap_positive (a : ι → ℝ) (ha : ∃ C : ℝ, ∀ i, ‖(a i : ℂ)‖ ≤ C)
    (hp : ∀ i, 0 ≤ a i) : (diagonalMap (fun i => (a i : ℂ)) ha).IsPositive := by
  refine ⟨diagonalMap_symmetric a ha, ?_⟩
  intro x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have hsym : inner ℂ (diagonalMap (fun i => (a i : ℂ)) ha x) x =
      inner ℂ x (diagonalMap (fun i => (a i : ℂ)) ha x) := diagonalMap_symmetric a ha x x
  rw [hsym]
  change 0 ≤ (∑' i, inner ℂ (x i) ((a i : ℂ)*x i)).re
  have ht : Summable (fun i => inner ℂ (x i) ((a i : ℂ)*x i)) := by
    simpa only [diagonalMap_apply] using lp.summable_inner x (diagonalMap (fun i => (a i : ℂ)) ha x)
  rw [Complex.re_tsum ht]
  apply tsum_nonneg
  intro i
  have he : (inner ℂ (x i) ((a i : ℂ)*x i)).re = a i*‖x i‖^2 := by
    rw [show (a i : ℂ)*x i = (a i : ℂ) • x i from rfl, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [he]
  exact mul_nonneg (hp i) (sq_nonneg _)

end
section
theorem summable_polynomial_heat {J : Type*} (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hs : Summable (fun j => Real.exp (-(1/2 : ℝ)*u j))) :
    Summable (fun j => Real.exp (-u j)*(1+u j^2)) := by
  have hscalar (x : ℝ) (hx : 0 ≤ x) :
      Real.exp (-x)*(1+x^2) ≤ 17*Real.exp (-(1/2 : ℝ)*x) := by
    have h := Real.add_one_le_exp (x/4)
    have he : x ≤ 4*Real.exp (x/4) := by linarith
    have he2 : x^2 ≤ 16*Real.exp (x/2) := by
      calc
        x^2 ≤ (4*Real.exp (x/4))^2 := pow_le_pow_left₀ hx he 2
        _ = 16*(Real.exp (x/4)*Real.exp (x/4)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; ring_nf
    have hm := mul_le_mul_of_nonneg_left he2 (Real.exp_nonneg (-x))
    have heq : Real.exp (-x)*(16*Real.exp (x/2)) = 16*Real.exp (-(1/2 : ℝ)*x) := by
      calc
        _ = 16*(Real.exp (-x)*Real.exp (x/2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; ring_nf
    rw [heq] at hm
    have hle : Real.exp (-x) ≤ Real.exp (-(1/2 : ℝ)*x) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (hs.mul_left 17)
  intro j
  exact hscalar (u j) (hu j)

end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*}

def basisDiagonal (b : HilbertBasis ι ℂ E) (p : ι → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) : E →L[ℂ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonalMap (fun i => (p i : ℂ)) hb).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem basisDiagonal_positive (b : HilbertBasis ι ℂ E) (p : ι → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) (hp : ∀ i, 0 ≤ p i) :
    (basisDiagonal b p hb).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  change ((inner ℂ (b.repr.symm (diagonalMap _ hb (b.repr x))) x).re : ℂ) = inner ℂ (b.repr.symm (diagonalMap _ hb (b.repr x))) x ∧
    0 ≤ (inner ℂ (b.repr.symm (diagonalMap _ hb (b.repr x))) x).re
  rw [b.repr.symm.inner_map_eq_flip]
  simp only [LinearIsometryEquiv.symm_symm]
  exact (ContinuousLinearMap.isPositive_iff_complex _).mp (diagonalMap_positive p hb hp) (b.repr x)

theorem basisDiagonal_eigen (b : HilbertBasis ι ℂ E) (p : ι → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) (i : ι) :
    basisDiagonal b p hb (b i) = (p i : ℂ) • b i := by
  classical
  change b.repr.symm (diagonalMap _ hb (b.repr (b i))) = _
  rw [b.repr_self, diagonalMap_single, mul_one]
  have he : (lp.single 2 i (p i : ℂ) : SequenceHilbert ι) = (p i : ℂ) • (lp.single 2 i (1 : ℂ) : SequenceHilbert ι) := by
    simpa only [smul_eq_mul, mul_one] using
      (lp.single_smul (E := fun _ : ι => ℂ) 2 i (p i : ℂ) (1 : ℂ))
  rw [he, map_smul, b.repr_symm_single]

theorem basisDiagonal_injective (b : HilbertBasis ι ℂ E) (p : ι → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) (hp : ∀ i, p i ≠ 0) :
    Function.Injective (basisDiagonal b p hb) :=
  b.repr.symm.injective.comp ((diagonalMap_injective _ hb (fun i =>
    Complex.ofReal_ne_zero.mpr (hp i))).comp b.repr.injective)

theorem basisDiagonal_trace (b : HilbertBasis ι ℂ E) (p : ι → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) :
    diagonalTrace b (basisDiagonal b p hb) = ∑' i, ENNReal.ofReal (p i) := by
  unfold diagonalTrace
  congr 1
  funext i
  rw [basisDiagonal_eigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  simp

theorem basisDiagonal_hasSum_trace (b : HilbertBasis ι ℂ E) (p : ι → ℝ)
    (hb : ∃ C : ℝ, ∀ i, ‖(p i : ℂ)‖ ≤ C) {z : ℝ} (hp : HasSum p z) :
    HasSum (fun i => (inner ℂ (b i) (basisDiagonal b p hb (b i))).re) z := by
  convert hp using 1
  funext i
  rw [basisDiagonal_eigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  simp

def heatPartition (u : ι → ℝ) : ℝ := ∑' i, Real.exp (-u i)

def gibbsWeight (u : ι → ℝ) (i : ι) : ℝ := Real.exp (-u i) / heatPartition u

theorem heatPartition_pos [Nonempty ι] (u : ι → ℝ) (hs : Summable (fun i => Real.exp (-u i))) :
    0 < heatPartition u := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hs.tsum_pos (fun _ => Real.exp_nonneg _) i (Real.exp_pos _)

theorem gibbsWeight_pos [Nonempty ι] (u : ι → ℝ) (hs : Summable (fun i => Real.exp (-u i))) (i : ι) :
    0 < gibbsWeight u i := div_pos (Real.exp_pos _) (heatPartition_pos u hs)

theorem gibbsWeight_hasSum [Nonempty ι] (u : ι → ℝ) (hs : Summable (fun i => Real.exp (-u i))) :
    HasSum (gibbsWeight u) 1 := by
  have hh := hs.hasSum.div_const (heatPartition u)
  change HasSum (gibbsWeight u) (heatPartition u / heatPartition u) at hh
  rwa [div_self (heatPartition_pos u hs).ne'] at hh

theorem gibbsWeight_bounded [Nonempty ι] (u : ι → ℝ) (hs : Summable (fun i => Real.exp (-u i))) :
    ∃ C : ℝ, ∀ i, ‖(gibbsWeight u i : ℂ)‖ ≤ C := by
  refine ⟨1, fun i => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gibbsWeight_pos u hs i)]
  have hh := (gibbsWeight_hasSum u hs).summable.le_tsum i (fun j _ => (gibbsWeight_pos u hs j).le)
  rwa [(gibbsWeight_hasSum u hs).tsum_eq] at hh

def spectralGibbs [Nonempty ι] (b : HilbertBasis ι ℂ E) (u : ι → ℝ)
    (hs : Summable (fun i => Real.exp (-u i))) : E →L[ℂ] E :=
  basisDiagonal b (gibbsWeight u) (gibbsWeight_bounded u hs)

theorem spectralGibbs_positive [Nonempty ι] (b : HilbertBasis ι ℂ E) (u : ι → ℝ)
    (hs : Summable (fun i => Real.exp (-u i))) : (spectralGibbs b u hs).IsPositive :=
  basisDiagonal_positive b _ _ (fun i => (gibbsWeight_pos u hs i).le)

theorem spectralGibbs_injective [Nonempty ι] (b : HilbertBasis ι ℂ E) (u : ι → ℝ)
    (hs : Summable (fun i => Real.exp (-u i))) : Function.Injective (spectralGibbs b u hs) :=
  basisDiagonal_injective b _ _ (fun i => (gibbsWeight_pos u hs i).ne')

theorem spectralGibbs_trace_one [CompleteSpace E] [Nonempty ι] (b : HilbertBasis ι ℂ E) (u : ι → ℝ)
    (hs : Summable (fun i => Real.exp (-u i))) {κ : Type*} (c : HilbertBasis κ ℂ E) :
    HasSum (fun j => (inner ℂ (c j) (spectralGibbs b u hs (c j))).re) 1 := by
  exact hasSum_trace_basis b c (spectralGibbs_positive b u hs)
    (basisDiagonal_hasSum_trace b _ _ (gibbsWeight_hasSum u hs))

theorem spectralGibbs_eigen [Nonempty ι] (b : HilbertBasis ι ℂ E) (u : ι → ℝ)
    (hs : Summable (fun i => Real.exp (-u i))) (i : ι) :
    spectralGibbs b u hs (b i) = (gibbsWeight u i : ℂ) • b i :=
  basisDiagonal_eigen b _ _ i

theorem log_gibbsWeight [Nonempty ι] (u : ι → ℝ) (hs : Summable (fun i => Real.exp (-u i))) (i : ι) :
    -Real.log (gibbsWeight u i) = u i + Real.log (heatPartition u) := by
  rw [gibbsWeight, Real.log_div (Real.exp_ne_zero _) (heatPartition_pos u hs).ne', Real.log_exp]
  ring

end
end
end SFLean.Full.Entropy.Vendor.QuantumTrace

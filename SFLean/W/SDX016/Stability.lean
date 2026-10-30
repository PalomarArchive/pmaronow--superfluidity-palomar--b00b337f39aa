module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.SDX016

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem coefficients_hasSum (b : HilbertBasis I ℂ H) (f : H) :
    HasSum (fun i => ‖inner ℂ (b i) f‖ ^ 2) (‖f‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply] using
    lp.hasSum_norm (p := 2) (by norm_num) (b.repr f)

omit [CompleteSpace H] in
theorem bounded_weight_summable (b : HilbertBasis I ℂ H) (w : I → ℝ)
    (C : ℝ) (hC : ∀ i, |w i| ≤ C) (f : H) :
    Summable (fun i => |w i| * ‖inner ℂ (b i) f‖ ^ 2) := by
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _))
    ((coefficients_hasSum b f).summable.mul_left C)

theorem same_basis_formDomain (K : Hamiltonian H I) (e : I → ℝ)
    (C : ℝ) (hC : ∀ i, |e i - K.energy i| ≤ C) :
    formDomain ({ basis := K.basis, energy := e } : Hamiltonian H I) =
      formDomain K := by
  ext f
  change Summable (fun i => |e i| * ‖inner ℂ (K.basis i) f‖ ^ 2) ↔
    Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2)
  have hw := bounded_weight_summable K.basis (fun i => e i - K.energy i) C hC f
  constructor
  · intro h
    apply Summable.of_nonneg_of_le
      (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (h.add hw)
    intro i
    have hab : |K.energy i| ≤ |e i| + |e i - K.energy i| := by
      calc
        |K.energy i| = |e i - (e i - K.energy i)| := by congr 1; ring
        _ ≤ |e i| + |e i - K.energy i| := abs_sub _ _
    simpa [add_mul] using mul_le_mul_of_nonneg_right hab
      (sq_nonneg ‖inner ℂ (K.basis i) f‖)
  · intro h
    apply Summable.of_nonneg_of_le
      (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (h.add hw)
    intro i
    have hab : |e i| ≤ |K.energy i| + |e i - K.energy i| := by
      calc
        |e i| = |K.energy i + (e i - K.energy i)| := by congr 1; ring
        _ ≤ |K.energy i| + |e i - K.energy i| := abs_add_le _ _
    simpa [add_mul] using mul_le_mul_of_nonneg_right hab
      (sq_nonneg ‖inner ℂ (K.basis i) f‖)

theorem heatRegular_of_lower_comparison (K : Hamiltonian H I)
    (b : HilbertBasis I ℂ H) (e : I → ℝ) (C : ℝ)
    (hC : ∀ i, K.energy i - C ≤ e i) (hK : HeatRegular K) :
    HeatRegular ({ basis := b, energy := e } : Hamiltonian H I) := by
  obtain ⟨⟨B, hB⟩, hsum⟩ := hK
  refine ⟨⟨B - C, fun i => (sub_le_sub_right (hB i) C).trans (hC i)⟩, ?_⟩
  intro t ht
  apply Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) _
    ((hsum t ht).mul_left (Real.exp (t * C)))
  intro i
  calc
    Real.exp (-t * e i) ≤ Real.exp (-t * (K.energy i - C)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hC i) (neg_nonpos.mpr ht.le))
    _ = Real.exp (t * C) * Real.exp (-t * K.energy i) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem same_basis_heatRegular (K : Hamiltonian H I) (e : I → ℝ)
    (C : ℝ) (hC : ∀ i, |e i - K.energy i| ≤ C) (hK : HeatRegular K) :
    HeatRegular ({ basis := K.basis, energy := e } : Hamiltonian H I) := by
  apply heatRegular_of_lower_comparison K K.basis e C _ hK
  intro i
  have h := (abs_le.mp (hC i)).1
  linarith

omit [CompleteSpace H] in
theorem fieldOperator_symmetric (A G : H →L[ℂ] H) (δ : ℝ)
    (hA : A.IsSymmetric) (hG : G.IsPositive) :
    (fieldOperator A G δ).IsSymmetric := by
  intro f g
  change inner ℂ (((2 / δ : ℝ) : ℂ) • A f + G f) g =
    inner ℂ f (((2 / δ : ℝ) : ℂ) • A g + G g)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hA.apply_clm, hG.isSymmetric.apply_clm]

omit [CompleteSpace H] in
theorem fieldOperator_pair_bound (A G : H →L[ℂ] H) (δ : ℝ) (f g : H) :
    ‖inner ℂ f (fieldOperator A G δ g)‖ ≤
      ‖fieldOperator A G δ‖ * ‖f‖ * ‖g‖ := by
  calc
    ‖inner ℂ f (fieldOperator A G δ g)‖ ≤ ‖f‖ * ‖fieldOperator A G δ g‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖fieldOperator A G δ‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left ((fieldOperator A G δ).le_opNorm g) (norm_nonneg _)
    _ = _ := by ring

theorem formPair_summable (K : Hamiltonian H I) (f g : H)
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) :
    Summable (fun i => (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
      inner ℂ (K.basis i) g) := by
  change Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2) at hf
  change Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) g‖ ^ 2) at hg
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ ((hf.add hg).div_const 2)
  intro i
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
  have h := mul_nonneg (abs_nonneg (K.energy i))
    (sq_nonneg (‖inner ℂ (K.basis i) f‖ - ‖inner ℂ (K.basis i) g‖))
  nlinarith

omit [CompleteSpace H] in
theorem pair_of_eigenbasis (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H)
    (v : I → ℝ) (hv : ∀ i, T (b i) = (v i : ℂ) • b i) (f g : H) :
    HasSum (fun i => (v i : ℂ) * star (inner ℂ (b i) f) * inner ℂ (b i) g)
      (inner ℂ f (T g)) := by
  have h := (T.hasSum (b.hasSum_repr g)).mapL (innerSL ℂ f)
  change HasSum _ (inner ℂ f (T g)) at h
  apply h.congr_fun
  intro i
  simp only [HilbertBasis.repr_apply_apply, map_smul, innerSL_apply_apply,
    hv, Complex.star_def, inner_conj_symm]
  ring

end SFLean.Full.W.SDX016

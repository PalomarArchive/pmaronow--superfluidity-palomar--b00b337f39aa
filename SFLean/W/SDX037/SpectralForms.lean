module

public import SFLean.Full.Thermal.Sandwich.Definitions
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section

open scoped BigOperators
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX037

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem basis_mass_hasSum (b : HilbertBasis I ℂ H) (f : H) :
    HasSum (fun j => ‖inner ℂ (b j) f‖ ^ 2) (‖f‖ ^ 2) := by
  convert Complex.hasSum_re (b.hasSum_inner_mul_inner f f) using 1
  · funext j
    rw [← inner_conj_symm f (b j), mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · exact norm_sq_eq_re_inner (𝕜 := ℂ) f

theorem formValue_eq_tsum (K : Hamiltonian H I) (f : H) :
    formValue K f = ∑' j, K.energy j * ‖inner ℂ (K.basis j) f‖ ^ 2 := by
  unfold formValue formPair
  have hterm (j : I) : (K.energy j : ℂ) * star (inner ℂ (K.basis j) f) *
      inner ℂ (K.basis j) f = ((K.energy j * ‖inner ℂ (K.basis j) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, RCLike.star_def, RCLike.conj_mul]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  simp only [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem energy_coefficients_summable (K : Hamiltonian H I) (f : H)
    (hf : f ∈ formDomain K) :
    Summable (fun j => K.energy j * ‖inner ℂ (K.basis j) f‖ ^ 2) := by
  apply Summable.of_norm
  change Summable (fun j => |K.energy j| * ‖inner ℂ (K.basis j) f‖ ^ 2) at hf
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm] using hf

theorem basis_mem_formDomain (K : Hamiltonian H I) (j : I) :
    K.basis j ∈ formDomain K := by
  classical
  have h : (fun k => |K.energy k| * ‖inner ℂ (K.basis k) (K.basis j)‖ ^ 2) =
      (fun k => if k = j then |K.energy j| else 0) := by
    funext k
    by_cases hk : k = j <;>
      simp [orthonormal_iff_ite.mp K.basis.orthonormal, hk,
        K.basis.orthonormal.norm_eq_one]
  change Summable _
  rw [h]
  exact (hasSum_ite_eq j |K.energy j|).summable

theorem basis_formValue (K : Hamiltonian H I) (j : I) :
    formValue K (K.basis j) = K.energy j := by
  classical
  rw [formValue_eq_tsum]
  have h : (fun k => K.energy k * ‖inner ℂ (K.basis k) (K.basis j)‖ ^ 2) =
      (fun k => if k = j then K.energy j else 0) := by
    funext k
    by_cases hk : k = j <;>
      simp [orthonormal_iff_ite.mp K.basis.orthonormal, hk,
        K.basis.orthonormal.norm_eq_one]
  rw [h, tsum_ite_eq]

theorem formValue_lower_bound (K : Hamiltonian H I) (B : ℝ)
    (hB : ∀ j, B ≤ K.energy j) (f : H) (hf : f ∈ formDomain K) :
    B * ‖f‖ ^ 2 ≤ formValue K f := by
  rw [formValue_eq_tsum]
  calc
    B * ‖f‖ ^ 2 = ∑' j, B * ‖inner ℂ (K.basis j) f‖ ^ 2 := by
      rw [tsum_mul_left, (basis_mass_hasSum K.basis f).tsum_eq]
    _ ≤ ∑' j, K.energy j * ‖inner ℂ (K.basis j) f‖ ^ 2 :=
      Summable.tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_right (hB j) (sq_nonneg _))
        ((basis_mass_hasSum K.basis f).summable.mul_left B)
        (energy_coefficients_summable K f hf)

theorem weighted_exp_bound (p E : I → ℝ) (a t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hptotal : ∑' j, p j = 1)
    (hEp : Summable (fun j => E j * p j)) (hmean : ∑' j, E j * p j = a)
    (hheat : Summable (fun j => Real.exp (-t * E j) * p j)) :
    Real.exp (-t * a) ≤ ∑' j, Real.exp (-t * E j) * p j := by
  have hleft := ((hps.mul_left (1 + t * a)).sub (hEp.mul_left t)).mul_left
    (Real.exp (-t * a))
  have htotal : (∑' j, Real.exp (-t * a) *
      ((1 + t * a) * p j - t * (E j * p j))) = Real.exp (-t * a) := by
    rw [tsum_mul_left, ((hps.mul_left (1 + t * a)).tsum_sub (hEp.mul_left t)),
      tsum_mul_left, tsum_mul_left, hptotal, hmean]
    ring
  rw [← htotal]
  apply Summable.tsum_le_tsum _ hleft hheat
  intro j
  calc
    Real.exp (-t * a) * ((1 + t * a) * p j - t * (E j * p j)) =
        (t * a - t * E j + 1) * (Real.exp (-t * a) * p j) := by ring
    _ ≤ Real.exp (t * a - t * E j) * (Real.exp (-t * a) * p j) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (mul_nonneg
        (Real.exp_nonneg _) (hp j))
    _ = Real.exp (-t * E j) * p j := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem unit_form_heat_bound (K : Hamiltonian H I) (t : ℝ) (f : H)
    (hf : f ∈ formDomain K) (hnorm : ‖f‖ = 1)
    (hheat : Summable (fun j => Real.exp (-t * K.energy j))) :
    Summable (fun j => Real.exp (-t * K.energy j) * ‖inner ℂ (K.basis j) f‖ ^ 2) ∧
      Real.exp (-t * formValue K f) ≤
        ∑' j, Real.exp (-t * K.energy j) * ‖inner ℂ (K.basis j) f‖ ^ 2 := by
  have hmass := basis_mass_hasSum K.basis f
  have htotal : (∑' j, ‖inner ℂ (K.basis j) f‖ ^ 2) = 1 := by
    rw [hmass.tsum_eq, hnorm, one_pow]
  have hle (j : I) : ‖inner ℂ (K.basis j) f‖ ^ 2 ≤ 1 := by
    rw [← htotal]
    exact hmass.summable.le_tsum j (fun _ _ => sq_nonneg _)
  have hs : Summable (fun j =>
      Real.exp (-t * K.energy j) * ‖inner ℂ (K.basis j) f‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (fun j => by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hle j) (Real.exp_nonneg (-t * K.energy j))) hheat
  refine ⟨hs, ?_⟩
  exact weighted_exp_bound _ K.energy (formValue K f) t (fun _ => sq_nonneg _)
    hmass.summable htotal (energy_coefficients_summable K f hf)
    (formValue_eq_tsum K f).symm hs

end SFLean.Full.W.SDX037

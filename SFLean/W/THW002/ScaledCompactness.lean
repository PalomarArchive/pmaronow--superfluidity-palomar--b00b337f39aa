module

public import SFLean.W.THW002.Rellich

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THW002

theorem scaled_energy_subsequence {d : ℕ} [NeZero d] {P : Type*} [Countable P]
    (W : P → ℕ → (Fin d → ℝ) → ℝ)
    (hW : ∀ p n, ContDiff ℝ ∞ (W p n))
    (c : Fin d → ℝ) {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hb : ∀ p n,
      (∫ x in realScaledCube d c r, (W p n x)^2 ∂flatLaw d) +
      (∫ x in realScaledCube d c r, ∑ i, (coordPartial (W p n) x i)^2 ∂flatLaw d) ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ p, ∀ ε > 0, ∃ N : ℕ,
      ∀ i ≥ N, ∀ k ≥ N,
        (∫ x in realScaledCube d c r, (W p (ν i) x-W p (ν k) x)^2 ∂flatLaw d) < ε := by
  let V : P → ℕ → (Fin d → ℝ) → ℝ := fun p n x => W p n (c+r • x)
  have hV (p : P) (n : ℕ) : ContDiff ℝ ∞ (V p n) :=
    (hW p n).comp (contDiff_const.add (contDiff_id.const_smul r))
  have hm : 0 < r^d := pow_pos hr d
  have hgrad (p : P) (n : ℕ) :
      r^d * (∫ x in realFinCube d, ∑ i, (coordPartial (V p n) x i)^2 ∂flatLaw d) =
        r^2 * (∫ x in realScaledCube d c r,
          ∑ i, (coordPartial (W p n) x i)^2 ∂flatLaw d) := by
    simp only [V, real_affine_coordPartial d _ (hW p n), mul_pow,
      ← Finset.mul_sum, integral_const_mul, realScaledCube_integral d c hr]
    ring
  have hbound (p : P) (n : ℕ) :
      (∫ x in realFinCube d, (V p n x)^2 ∂flatLaw d) +
      (∫ x in realFinCube d, ∑ i, (coordPartial (V p n) x i)^2 ∂flatLaw d) ≤
        (1+r^2)*C/r^d := by
    apply (le_div_iff₀ hm).mpr
    have ha : 0 ≤ ∫ x in realScaledCube d c r, (W p n x)^2 ∂flatLaw d :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hg : 0 ≤ ∫ x in realScaledCube d c r,
        ∑ i, (coordPartial (W p n) x i)^2 ∂flatLaw d :=
      integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hv := realScaledCube_integral d c hr (fun x => (W p n x)^2)
    change (∫ x in realScaledCube d c r, (W p n x)^2 ∂flatLaw d) =
      r^d * (∫ x in realFinCube d, (V p n x)^2 ∂flatLaw d) at hv
    have h := hb p n
    have hmul := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left ha) h)
      (sq_nonneg r)
    nlinarith [hgrad p n]
  obtain ⟨ν, hν, ht⟩ := real_countable_cube_energy_subsequence V hV
    (fun _ => (1+r^2)*C/r^d) (fun _ => by positivity) hbound
  refine ⟨ν, hν, ?_⟩
  intro p ε hε
  obtain ⟨N, hN⟩ := ht p (ε/r^d) (div_pos hε hm)
  refine ⟨N, fun i hi k hk => ?_⟩
  rw [realScaledCube_integral d c hr]
  exact (mul_lt_mul_of_pos_left (hN i hi k hk) hm).trans_eq
    (mul_div_cancel₀ ε hm.ne')

end SFLean.Full.W.THW002

module

public import SFLean.W.OPW020.RellichCompactness

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology
namespace SFLean.Full.W.OPW020

/-- The real cube subsequence estimate after translation and scaling. -/
theorem real_scaledCube_energy_subsequence {d : ℕ} [NeZero d]
    {P : Type*} [Countable P] (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (W : P → ℕ → (Fin d → ℝ) → ℝ)
    (hW : ∀ p j, ContDiff ℝ ∞ (W p j)) {C : ℝ} (hC : 0 < C)
    (hb : ∀ p j,
      (∫ x in realScaledCube d c r, (W p j x)^2 ∂standardLaw _) +
      (∫ x in realScaledCube d c r, ∑ i, (coordPartial (W p j) x i)^2
        ∂standardLaw _) ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ p, ∀ ε > 0, ∃ M : ℕ,
      ∀ i ≥ M, ∀ j ≥ M,
        (∫ x in realScaledCube d c r, (W p (ν i) x - W p (ν j) x)^2
          ∂standardLaw _) < ε := by
  let V : P → ℕ → (Fin d → ℝ) → ℝ := fun p j x => W p j (c + r • x)
  have hV (p : P) (j : ℕ) : ContDiff ℝ ∞ (V p j) :=
    (hW p j).comp (contDiff_const.add (contDiff_id.const_smul r))
  have hrpow : 0 < r^d := pow_pos hr d
  have hid (p : P) (j : ℕ) :
      r^d * ((∫ x in realFinCube d, (V p j x)^2 ∂standardLaw _) +
        (∫ x in realFinCube d, ∑ i, (coordPartial (V p j) x i)^2 ∂standardLaw _)) =
      (∫ x in realScaledCube d c r, (W p j x)^2 ∂standardLaw _) +
        r^2 * (∫ x in realScaledCube d c r, ∑ i, (coordPartial (W p j) x i)^2
          ∂standardLaw _) := by
    dsimp only [V]
    simp_rw [real_affine_coordPartial d _ (hW p j), mul_pow, ← Finset.mul_sum]
    rw [integral_const_mul, realScaledCube_integral d c hr,
      realScaledCube_integral d c hr]
    ring
  have hbV (p : P) (j : ℕ) :
      (∫ x in realFinCube d, (V p j x)^2 ∂standardLaw _) +
        (∫ x in realFinCube d, ∑ i, (coordPartial (V p j) x i)^2 ∂standardLaw _) ≤
          ((1 + r^2)*C)/r^d := by
    have ha : 0 ≤ ∫ x in realScaledCube d c r, (W p j x)^2 ∂standardLaw _ :=
      integral_nonneg (fun _ => sq_nonneg _)
    have he : 0 ≤ ∫ x in realScaledCube d c r,
        ∑ i, (coordPartial (W p j) x i)^2 ∂standardLaw _ :=
      integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have h1 := (le_add_of_nonneg_right he).trans (hb p j)
    have h2 := (le_add_of_nonneg_left ha).trans (hb p j)
    apply (le_div_iff₀ hrpow).mpr
    rw [mul_comm, hid]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
  obtain ⟨ν, hν, h⟩ := real_countable_cube_energy_subsequence V hV
    (fun _ => ((1 + r^2)*C)/r^d) (fun _ => by positivity) hbV
  refine ⟨ν, hν, ?_⟩
  intro p ε hε
  obtain ⟨M, hM⟩ := h p (ε/r^d) (div_pos hε hrpow)
  refine ⟨M, fun i hi j hj => ?_⟩
  rw [realScaledCube_integral d c hr]
  simpa only [V, mul_comm] using (lt_div_iff₀ hrpow).mp (hM i hi j hj)

end SFLean.Full.W.OPW020

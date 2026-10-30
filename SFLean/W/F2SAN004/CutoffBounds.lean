module

public import SFLean.Full.Fix2.SAND.Domain

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators NNReal

namespace SFLean.Full.W.F2SAN004

open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

section Products

variable {Y : Type*} [PseudoMetricSpace Y]

theorem bounded_lipschitz_mul {f g : Y → ℝ} {Lf Lg Mf Mg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hfbound : ∀ x, |f x| ≤ Mf) (hgbound : ∀ x, |g x| ≤ Mg) :
    LipschitzWith (Mf * Lg + Mg * Lf) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfdiff : |f x - f y| ≤ Lf * dist x y := by
    simpa only [Real.dist_eq] using hf.dist_le_mul x y
  have hgdiff : |g x - g y| ≤ Lg * dist x y := by
    simpa only [Real.dist_eq] using hg.dist_le_mul x y
  rw [Real.dist_eq]
  calc
    |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ (Mf : ℝ) * (Lg * dist x y) + (Lf * dist x y) * Mg :=
      add_le_add (mul_le_mul (hfbound x) hgdiff (abs_nonneg _) Mf.coe_nonneg)
        (mul_le_mul hfdiff (hgbound y) (abs_nonneg _)
          (mul_nonneg Lf.coe_nonneg dist_nonneg))
    _ = ((Mf * Lg + Mg * Lf : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_add, NNReal.coe_mul]
      ring

theorem bounded_lipschitz_finset_prod {A : Type*} (f : A → Y → ℝ) (s : Finset A) :
    (∀ i ∈ s, ∃ M L : ℝ≥0, (∀ x, |f i x| ≤ M) ∧ LipschitzWith L (f i)) →
      ∃ M L : ℝ≥0, (∀ x, |∏ i ∈ s, f i x| ≤ M) ∧
        LipschitzWith L (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, 0, by simp, by simp⟩
  | @insert i s hi ih =>
    intro h
    obtain ⟨Mf, Lf, hfbound, hf⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨Mg, Lg, hgbound, hg⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨Mf * Mg, Mf * Lg + Mg * Lf, ?_, ?_⟩
    · intro x
      simpa only [Finset.prod_insert hi, abs_mul, NNReal.coe_mul] using
        mul_le_mul (hfbound x) (hgbound x) (abs_nonneg _) Mf.coe_nonneg
    · simpa only [Finset.prod_insert hi] using bounded_lipschitz_mul hf hg hfbound hgbound

end Products

variable {X : Type} [MeasurableSpace X] {N C d : ℕ} (B : ColorGeometry X N C)

theorem colorAmplitude_eq_zero_of_not_allowed (hB : ColorBounds B)
    (σ : Assignment N C) (x : Configuration X N)
    (hx : x ∈ originalAllowed B) (hσ : x ∉ colorAllowed B σ) :
    colorAmplitude B σ x = 0 := by
  classical
  by_contra ha
  apply hσ
  refine ⟨fun i _ => hx.1 i, fun i j hij _ _ => hx.2 i j hij, ?_⟩
  intro i n hin
  by_contra hn
  apply ha
  unfold colorAmplitude
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [hin, hB.2.2.2.1 n (x i) hn, mul_zero]

variable (R : FlatCharts X d)

/-- Bounded cutoff lifts yield bounded Lipschitz amplitudes on configuration lifts. -/
theorem colorAmplitude_lift_bounded_lipschitz (hpositive : PositiveCutoffs B)
    (hlip : LipschitzCutoffs B R) (σ : Assignment N C) :
    ∃ M L : ℝ≥0,
      (∀ y : Fin N → FlatSpace d,
        |colorAmplitude B σ (fun i => R.project (y i))| ≤ M) ∧
      LipschitzWith L (fun y : Fin N → FlatSpace d =>
        colorAmplitude B σ (fun i => R.project (y i))) := by
  classical
  apply bounded_lipschitz_finset_prod
  intro i _
  cases hin : σ i with
  | none =>
    exact ⟨1, 0, by simp, LipschitzWith.const (1 : ℝ)⟩
  | some n =>
    obtain ⟨L, hL⟩ := hlip n
    refine ⟨‖Real.sqrt (B.weight n)‖₊, ‖Real.sqrt (B.weight n)‖₊ * L, ?_, ?_⟩
    · intro y
      have hp := hpositive n (R.project (y i))
      change |Real.sqrt (B.weight n) * B.cutoff n (R.project (y i))| ≤ _
      rw [abs_mul]
      simpa only [Real.norm_eq_abs, coe_nnnorm, mul_one] using
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩)
          (abs_nonneg (Real.sqrt (B.weight n)))
    · apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      have hd : |B.cutoff n (R.project (y i)) - B.cutoff n (R.project (z i))| ≤
          L * dist (y i) (z i) := by
        simpa only [Real.dist_eq] using hL.dist_le_mul (y i) (z i)
      calc
        _ ≤ |Real.sqrt (B.weight n)| * (L * dist (y i) (z i)) :=
          mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ ≤ |Real.sqrt (B.weight n)| * (L * dist y z) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dist_le_pi_dist y z i) L.coe_nonneg) (abs_nonneg _)
        _ = ((‖Real.sqrt (B.weight n)‖₊ * L : ℝ≥0) : ℝ) * dist y z := by
          simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
          ring

end SFLean.Full.W.F2SAN004

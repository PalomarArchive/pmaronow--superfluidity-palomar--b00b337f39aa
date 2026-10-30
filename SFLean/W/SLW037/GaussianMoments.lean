module

public import SFLean.W.SLW037.RawBounds
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH024.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def gaussianPrefactor (s : Duration) : ℝ :=
  Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ)

lemma gaussianPrefactor_pos (s : Duration) : 0 < gaussianPrefactor s :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) s.property) _

def endpointEnergy (N : ℕ) (Y Z : Start N) : ℝ := ∑ i, ‖Z i - Y i‖ ^ 2

lemma endpointEnergy_nonneg (N : ℕ) (Y Z : Start N) : 0 ≤ endpointEnergy N Y Z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma endpointDensity_formula (N : ℕ) (s : Duration) (Y Z : Start N) :
    (∏ i, heatDensity s (Z i - Y i)) = gaussianPrefactor s ^ N *
      Real.exp (-endpointEnergy N Y Z / (4 * s.val)) := by
  simp only [heatDensity, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  simp only [endpointEnergy, ← Finset.sum_div, ← Finset.sum_neg_distrib]

lemma mul_exp_neg_le (u a : ℝ) (ha : 0 < a) : u * Real.exp (-u/a) ≤ a := by
  have h : u/a ≤ Real.exp (u/a) := by linarith [Real.add_one_le_exp (u/a)]
  calc
    _ = a * ((u/a) * Real.exp (-u/a)) := by field_simp
    _ ≤ a * (Real.exp (u/a) * Real.exp (-u/a)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)) ha.le
    _ = a := by rw [← Real.exp_add, show u/a + -u/a = 0 by ring, Real.exp_zero, mul_one]

lemma endpoint_weight_second_moment (N : ℕ) (L : Length) (s : Duration) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y Z : Start N,
      ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (Z i - Y i)‖ ^ 2) * endpointWeight N s Y Z ≤
        ENNReal.ofReal K * endpointWeight N (addDuration s s) Y Z := by
  let t := addDuration s s
  let P := gaussianPrefactor s ^ N
  let Q := gaussianPrefactor t ^ N
  let K := L.val⁻¹ ^ 2 * (N : ℝ) * (8 * s.val) * P / Q
  have hP : 0 < P := pow_pos (gaussianPrefactor_pos s) _
  have hQ : 0 < Q := pow_pos (gaussianPrefactor_pos t) _
  have hs := s.property
  have hL := L.property
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro Y Z
  have hprod (r : Duration) : endpointWeight N r Y Z =
      ENNReal.ofReal (∏ i, heatDensity r (Z i - Y i)) := by
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      mul_nonneg (gaussianPrefactor_pos r).le (Real.exp_nonneg _))).symm
  rw [hprod s, hprod t, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [endpointDensity_formula, endpointDensity_formula]
  let D := endpointEnergy N Y Z
  have hnorm : ‖L.val⁻¹ • ∑ i, (Z i - Y i)‖ ^ 2 ≤ L.val⁻¹ ^ 2 * (N : ℝ) * D := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_sum_sq_le _) (sq_nonneg _)).trans_eq
      (by simp [D, endpointEnergy, mul_assoc])
  have hexp : Real.exp (-D / (4 * s.val)) =
      Real.exp (-D / (8 * s.val)) * Real.exp (-D / (8 * s.val)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (L.val⁻¹ ^ 2 * (N : ℝ) * D) * P * Real.exp (-D / (4*s.val)) :=
      by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm hP.le)
          (Real.exp_nonneg _)
    _ = (L.val⁻¹ ^ 2 * (N : ℝ) * P * Real.exp (-D/(8*s.val))) *
        (D * Real.exp (-D/(8*s.val))) := by rw [hexp]; ring
    _ ≤ (L.val⁻¹ ^ 2 * (N : ℝ) * P * Real.exp (-D/(8*s.val))) * (8*s.val) :=
      mul_le_mul_of_nonneg_left (mul_exp_neg_le D (8*s.val) (by positivity)) (by positivity)
    _ = K * (gaussianPrefactor t ^ N * Real.exp (-D / (4 * t.val))) := by
      have ht : -D / (4*t.val) = -D / (8*s.val) := by dsimp [t, addDuration]; ring
      change _ = (L.val⁻¹ ^ 2 * (N : ℝ) * (8*s.val) * P / Q) *
        (Q * Real.exp (-D / (4*t.val)))
      rw [ht]
      field_simp [hQ.ne']
      <;> ring

lemma lifted_weight_sum_bound (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N)
    (C : ℝ) (hC : ∀ z : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity s (z + L.val • integerVector k))) ≤
        ENNReal.ofReal C) :
    (∑' k : Sector N, endpointWeight N s Y (liftedEndpoint N L Z k)) ≤
      ENNReal.ofReal C ^ N := by
  simp only [endpointWeight, liftedEndpoint, add_sub_right_comm]
  rw [SFLean.Full.W.PATH024.tsum_fin_prod N (fun i k =>
    ENNReal.ofReal (heatDensity s (Z i - Y i + L.val • integerVector k)))]
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun _ _ => hC _
    _ = _ := by simp

end SFLean.Full.W.SLW037

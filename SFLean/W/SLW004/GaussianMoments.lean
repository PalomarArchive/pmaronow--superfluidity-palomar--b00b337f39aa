module

public import SFLean.W.SLW004.Common
public import SFLean.W.PATH009.GaussianLattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW004
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def doubleDuration (s : Duration) : Duration :=
  ⟨2 * s.val, mul_pos (by norm_num) s.property⟩

def heatPrefactor (s : Duration) : ℝ :=
  Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ)

theorem heatPrefactor_pos (s : Duration) : 0 < heatPrefactor s := by
  apply Real.rpow_pos_of_pos
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) s.property

theorem heatDensity_nonneg (s : Duration) (d : R3) : 0 ≤ heatDensity s d :=
  mul_nonneg (heatPrefactor_pos s).le (Real.exp_nonneg _)

theorem heat_product (N : ℕ) (s : Duration) (d : Fin N → R3) :
    (∏ i, heatDensity s (d i)) = heatPrefactor s ^ N *
      Real.exp (-(∑ i, ‖d i‖ ^ 2) / (4 * s.val)) := by
  simp only [heatDensity, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, heatPrefactor]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem energy_gaussian_bound (s : Duration) (E : ℝ) :
    E * Real.exp (-E / (4 * s.val)) ≤
      (8 * s.val) * Real.exp (-E / (8 * s.val)) := by
  have hs : 0 < 8 * s.val := mul_pos (by norm_num) s.property
  have hu : E / (8 * s.val) * Real.exp (-(E / (8 * s.val))) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
  have he : E * Real.exp (-E / (8 * s.val)) ≤ 8 * s.val := by
    calc
      _ = (8 * s.val) * (E / (8 * s.val) *
          Real.exp (-(E / (8 * s.val)))) := by
        rw [neg_div]
        field_simp [s.property.ne']
      _ ≤ (8 * s.val) * 1 := mul_le_mul_of_nonneg_left hu hs.le
      _ = _ := mul_one _
  have hex : -E / (4 * s.val) = -E / (8 * s.val) + -E / (8 * s.val) := by ring
  rw [hex, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)

def heatMomentConstant (N : ℕ) (s : Duration) : ℝ :=
  (8 * s.val) * (heatPrefactor s ^ N / heatPrefactor (doubleDuration s) ^ N)

theorem heatMomentConstant_nonneg (N : ℕ) (s : Duration) :
    0 ≤ heatMomentConstant N s := by
  unfold heatMomentConstant
  exact mul_nonneg (mul_nonneg (by norm_num) s.property.le)
    (div_nonneg (pow_nonneg (heatPrefactor_pos s).le _)
      (pow_nonneg (heatPrefactor_pos _).le _))

theorem energy_heat_product_bound (N : ℕ) (s : Duration) (d : Fin N → R3) :
    (∑ i, ‖d i‖ ^ 2) * (∏ i, heatDensity s (d i)) ≤
      heatMomentConstant N s * ∏ i, heatDensity (doubleDuration s) (d i) := by
  rw [heat_product, heat_product]
  let E : ℝ := ∑ i, ‖d i‖ ^ 2
  calc
    E * (heatPrefactor s ^ N * Real.exp (-E / (4 * s.val))) =
        heatPrefactor s ^ N * (E * Real.exp (-E / (4 * s.val))) := by ring
    _ ≤ heatPrefactor s ^ N * ((8 * s.val) * Real.exp (-E / (8 * s.val))) :=
      mul_le_mul_of_nonneg_left (energy_gaussian_bound s E)
        (pow_nonneg (heatPrefactor_pos s).le _)
    _ = heatMomentConstant N s *
        (heatPrefactor (doubleDuration s) ^ N *
          Real.exp (-E / (4 * (doubleDuration s).val))) := by
      have hden : heatPrefactor (doubleDuration s) ^ N ≠ 0 :=
        pow_ne_zero _ (heatPrefactor_pos _).ne'
      unfold heatMomentConstant
      rw [show 4 * (doubleDuration s).val = 8 * s.val by dsimp [doubleDuration]; ring]
      field_simp [hden]

def windingHeatConstant (N : ℕ) (L : Length) (s : Duration) : ℝ :=
  (L.val⁻¹) ^ 2 * (N : ℝ) * heatMomentConstant N s

theorem windingHeatConstant_nonneg (N : ℕ) (L : Length) (s : Duration) :
    0 ≤ windingHeatConstant N L s :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (heatMomentConstant_nonneg N s)

theorem winding_heat_product_bound (N : ℕ) (L : Length) (s : Duration)
    (X Y : Start N) :
    ENNReal.ofReal (‖L.val⁻¹ • ∑ i, (Y i - X i)‖ ^ 2) * endpointWeight N s X Y ≤
      ENNReal.ofReal (windingHeatConstant N L s) *
        endpointWeight N (doubleDuration s) X Y := by
  let d : Fin N → R3 := fun i => Y i - X i
  have hp : 0 ≤ ∏ i, heatDensity s (d i) :=
    Finset.prod_nonneg fun i _ => heatDensity_nonneg s (d i)
  have hn : ‖L.val⁻¹ • ∑ i, d i‖ ^ 2 ≤
      (L.val⁻¹) ^ 2 * (N : ℝ) * ∑ i, ‖d i‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_sum_sq_le N d) (sq_nonneg L.val⁻¹)
  have hb : ‖L.val⁻¹ • ∑ i, d i‖ ^ 2 * ∏ i, heatDensity s (d i) ≤
      windingHeatConstant N L s * ∏ i, heatDensity (doubleDuration s) (d i) := by
    calc
      _ ≤ ((L.val⁻¹) ^ 2 * (N : ℝ) * ∑ i, ‖d i‖ ^ 2) *
          ∏ i, heatDensity s (d i) := mul_le_mul_of_nonneg_right hn hp
      _ = ((L.val⁻¹) ^ 2 * (N : ℝ)) *
          ((∑ i, ‖d i‖ ^ 2) * ∏ i, heatDensity s (d i)) := by ring
      _ ≤ ((L.val⁻¹) ^ 2 * (N : ℝ)) *
          (heatMomentConstant N s * ∏ i, heatDensity (doubleDuration s) (d i)) :=
        mul_le_mul_of_nonneg_left (energy_heat_product_bound N s d) (by positivity)
      _ = _ := by rw [windingHeatConstant]; ring
  have hw (t : Duration) : endpointWeight N t X Y =
      ENNReal.ofReal (∏ i, heatDensity t (d i)) := by
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => heatDensity_nonneg t (d i))).symm
  rw [hw s, hw (doubleDuration s), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (windingHeatConstant_nonneg N L s)]
  exact ENNReal.ofReal_le_ofReal hb

theorem lattice_endpoint_bound (N : ℕ) (L : Length) (s : Duration) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ X Y : Start N,
      (∑' k : Sector N, endpointWeight N s X (liftedEndpoint N L Y k)) ≤ C := by
  obtain ⟨C, _hC, hC⟩ := PATH009.GaussianLatticeBoundStatement_holds L s
  refine ⟨ENNReal.ofReal C ^ N, by simp, ?_⟩
  intro X Y
  have hd (i : Fin N) (k : Fin 3 → ℤ) :
      Y i + L.val • integerVector k - X i = (Y i - X i) + L.val • integerVector k := by
    abel
  simp only [endpointWeight, liftedEndpoint, hd]
  rw [lattice_product_tsum (A := Fin 3 → ℤ) N
    (fun i k => ENNReal.ofReal (heatDensity s ((Y i - X i) + L.val • integerVector k)))]
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC (Y i - X i)
    _ = _ := by simp

end SFLean.Full.W.SLW004

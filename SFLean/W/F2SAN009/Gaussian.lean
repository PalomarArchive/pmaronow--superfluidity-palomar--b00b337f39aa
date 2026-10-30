module

public import SFLean.Full.Thermal.Slab.Laws
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.F2SAN009
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem summable_lattice_exponential {c : ℝ} (hc : c < 0) :
    Summable (fun k : ℤ => Real.exp (c * |(k : ℝ)|)) := by
  have h := Real.summable_exp_nat_mul_iff.mpr hc
  apply Summable.of_nat_of_neg <;> simpa [mul_comm] using h

theorem summable_shifted_gaussian {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) + d) ^ 2)) := by
  have h := (summable_lattice_exponential (c := -c / 2) (by linarith)).mul_left
    (Real.exp (c * (d ^ 2 + 1)))
  apply h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro k
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ : |(k : ℝ)| ≤ (k : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|(k : ℝ)| - 1), sq_abs (k : ℝ)]
  have h₂ : (k : ℝ) ^ 2 / 2 - d ^ 2 ≤ ((k : ℝ) + d) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + 2 * d)]
  nlinarith

theorem tsum_finite_product {α : Type*} (n : ℕ) (f : Fin n → α → ℝ≥0∞) :
    (∑' k : Fin n → α, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right]

theorem scalar_gaussian_tsum_ne_top (L : Length) (b : ℝ) (hb : 0 < b) (a : ℝ) :
    (∑' k : ℤ, ENNReal.ofReal (Real.exp (-(a + L.val * k) ^ 2 / b))) ≠ ⊤ := by
  have hs : Summable (fun k : ℤ => Real.exp (-(a + L.val * k) ^ 2 / b)) := by
    convert summable_shifted_gaussian (c := L.val ^ 2 / b)
      (div_pos (sq_pos_of_pos L.property) hb) (a / L.val) using 1
    ext k
    congr 1
    field_simp [ne_of_gt L.property, ne_of_gt hb]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
  exact ENNReal.ofReal_ne_top

theorem heatDensity_factor (β : Duration) (v : R3) :
    ENNReal.ofReal (heatDensity β v) =
      ENNReal.ofReal ((4 * Real.pi * β.val) ^ (-3 / 2 : ℝ)) *
        ∏ c : Fin 3, ENNReal.ofReal (Real.exp (-(v c) ^ 2 / (4 * β.val))) := by
  have he : -‖v‖ ^ 2 / (4 * β.val) = ∑ c : Fin 3, -(v c) ^ 2 / (4 * β.val) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
  unfold heatDensity
  have hp : 0 ≤ 4 * Real.pi * β.val :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) β.property.le
  rw [Real.rpow_eq_pow, ENNReal.ofReal_mul (Real.rpow_nonneg hp (-3 / 2 : ℝ)), he, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

theorem heatDensity_lift_tsum_ne_top (L : Length) (β : Duration) (x y : R3) :
    (∑' k : Fin 3 → ℤ,
      ENNReal.ofReal (heatDensity β (y + L.val • integerVector k - x))) ≠ ⊤ := by
  have hcoord (k : Fin 3 → ℤ) (c : Fin 3) :
      (y + L.val • integerVector k - x) c = y c - x c + L.val * (k c : ℝ) := by
    simp [integerVector]
    ring
  simp_rw [heatDensity_factor, hcoord]
  rw [ENNReal.tsum_mul_left, tsum_finite_product 3 (fun c (k : ℤ) =>
    ENNReal.ofReal (Real.exp (-(y c - x c + L.val * (k : ℝ)) ^ 2 / (4 * β.val))))]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact ENNReal.prod_ne_top (fun c _ =>
    scalar_gaussian_tsum_ne_top L (4 * β.val) (mul_pos (by norm_num) β.property) (y c - x c))

theorem endpointWeight_lift_tsum_ne_top (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) : (∑' k : Sector N, endpointWeight N β X (liftedEndpoint N L Y k)) ≠ ⊤ := by
  unfold endpointWeight liftedEndpoint
  rw [tsum_finite_product N (fun i k =>
    ENNReal.ofReal (heatDensity β (Y i + L.val • integerVector k - X i)))]
  exact ENNReal.prod_ne_top (fun i _ => heatDensity_lift_tsum_ne_top L β (X i) (Y i))

theorem normalizedEuclideanBridge_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  unfold normalizedEuclideanBridge
  infer_instance

theorem euclideanBridge_mass (N : ℕ) (β : Duration) (X Y : Start N) :
    euclideanBridge N β X Y univ = endpointWeight N β X Y := by
  have := normalizedEuclideanBridge_probability N β X Y
  simp [euclideanBridge]

theorem freeBridge_mass_ne_top (g : Geometry) (N : ℕ) (u : ℝ) (X Y : Start N) :
    freeBridge g N u X Y univ ≠ ⊤ := by
  cases g with
  | torus L =>
    simp only [freeBridge, Measure.sum_apply _ MeasurableSet.univ, euclideanBridge_mass]
    exact endpointWeight_lift_tsum_ne_top N L (duration u) X Y
  | container U =>
    simp only [freeBridge, euclideanBridge_mass, endpointWeight]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

end SFLean.Full.W.F2SAN009

module

public import SFLean.Full.Torus.Exposure
public import OAI.Analysis.HardSphere.PathBounds.LatticeExponentialSum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX021
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem lattice_sum_finite (n : ℕ) :
    (∑' k : Fin n → ℤ, ∏ c, ENNReal.ofReal (Real.exp (-|(k c : ℝ)|/3))) < ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change (∑' c : ℤ × (Fin n → ℤ), ENNReal.ofReal (Real.exp (-|(c.1 : ℝ)|/3)) *
      ∏ i, ENNReal.ofReal (Real.exp (-|(c.2 i : ℝ)|/3))) < ⊤
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top OAI.HardSphere.latticeExponential_summable.tsum_ofReal_lt_top ih

theorem coordinate_gaussian_bound (L d : ℝ) (hL : 3 ≤ L) (k : ℤ) :
    (8/3 : ℝ)*|(k : ℝ)| - d^2 ≤ (d + L*(k : ℝ))^2 := by
  have hk : |(k : ℝ)| ≤ (k : ℝ)^2 := by
    have hki : |k| ≤ k^2 := by simpa only [Int.natCast_natAbs] using Int.natAbs_le_self_sq k
    exact_mod_cast hki
  have hL2 : (16/3 : ℝ) ≤ L^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hL2 (sq_nonneg (k : ℝ))
  nlinarith [sq_nonneg (2*d+L*(k : ℝ))]

theorem heat_lattice_bound (L : Length) (β : Duration) (hL : 3 ≤ L.val) (hβ : β.val ≤ 2)
    (X Y : R3) (k : Fin 3 → ℤ) :
    ENNReal.ofReal (heatDensity β (Y + L.val • integerVector k - X)) ≤
      ENNReal.ofReal ((4*Real.pi*β.val)^(-3/2 : ℝ) * Real.exp (‖Y-X‖^2/8)) *
        ∏ c, ENNReal.ofReal (Real.exp (-|(k c : ℝ)|/3)) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    coordinate_gaussian_bound L.val (Y c-X c) hL (k c))
  have hs : (8/3 : ℝ)*(∑ c, |(k c : ℝ)|) - ‖Y-X‖^2 ≤
      ‖Y + L.val • integerVector k - X‖^2 := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, integerVector,
      smul_eq_mul, sub_add_eq_add_sub] using hsum
  have hd : 0 < 4*β.val := mul_pos (by norm_num) β.property
  have he : -‖Y + L.val • integerVector k - X‖^2/(4*β.val) ≤
      ‖Y-X‖^2/8 + ∑ c, -|(k c : ℝ)|/3 := by
    have hb : 4*β.val ≤ 8 := by linarith
    have hh : ‖Y + L.val • integerVector k - X‖^2/8 ≤
        ‖Y + L.val • integerVector k - X‖^2/(4*β.val) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hd hb
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [neg_div] at *
    linarith only [hs, hh]
  have hβ0 := β.property
  have hC : 0 ≤ (4*Real.pi*β.val)^(-3/2 : ℝ) := by positivity
  have hp : ∏ c, ENNReal.ofReal (Real.exp (-|(k c : ℝ)|/3)) =
      ENNReal.ofReal (Real.exp (∑ c, -|(k c : ℝ)|/3)) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    intro c _
    positivity
  simp only [heatDensity, Real.rpow_eq_pow, ENNReal.ofReal_mul hC]
  rw [hp]
  have he' := mul_le_mul' (le_refl (ENNReal.ofReal ((4*Real.pi*β.val)^(-3/2 : ℝ))))
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he))
  simpa only [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc] using he'

theorem torusBridge_one_finite (L : Length) (β : Duration) (hL : 3 ≤ L.val)
    (hβ : β.val ≤ 2) (X Y : Start 1) : IsFiniteMeasure (torusBridge 1 L β X Y) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  have hproj : Continuous (projectedPath 1 L) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ContainerPath 1 × Time => projectConfiguration 1 L (z.1 z.2))
    unfold projectConfiguration project
    fun_prop
  have hm (k : Sector 1) :
      ((euclideanBridge 1 β X (liftedEndpoint 1 L Y k)).map (projectedPath 1 L)) univ =
        ENNReal.ofReal (heatDensity β (Y 0+L.val • integerVector (k 0)-X 0)) := by
    rw [Measure.map_apply hproj.measurable MeasurableSet.univ, preimage_univ]
    simp [euclideanBridge, endpointWeight, normalizedEuclideanBridge, liftedEndpoint]
  constructor
  rw [torusBridge, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [hm]
  have ht := (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).tsum_eq
    (fun k : Fin 3 → ℤ => ENNReal.ofReal (heatDensity β
      (Y 0+L.val • integerVector k-X 0)))
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero] at ht
  rw [ht]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun k => heat_lattice_bound L β hL hβ (X 0) (Y 0) k))
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lattice_sum_finite 3)

end SFLean.Full.W.LTX021

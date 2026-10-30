module

public import SFLean.W.F2SAN009.Gaussian
public import SFLean.W.PATH009.GaussianLattice

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM14
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def latticeMajorant (k : ℤ) : ℝ := Real.exp (1-|(k:ℝ)|)
def latticeSum : ℝ := ∑' k : ℤ, latticeMajorant k

theorem latticeMajorant_summable : Summable latticeMajorant := by
  change Summable (fun k : ℤ => Real.exp (1-|(k:ℝ)|))
  simpa [latticeMajorant, Real.exp_sub, Real.exp_neg, div_eq_mul_inv,
    Real.exp_add, sub_eq_add_neg] using
    (PATH009.integer_exp_summable 1 (by norm_num)).mul_left (Real.exp 1)

theorem latticeSum_pos : 0 < latticeSum := by
  have h : 0 < latticeMajorant 0 := Real.exp_pos _
  exact h.trans_le ((latticeMajorant_summable).le_tsum 0
    (fun _ _ => (Real.exp_pos _).le))

theorem shifted_square_gap (L a : ℝ) (hL : 100 ≤ L) (ha : |a| ≤ L/2)
    (k : ℤ) : L^2*((k:ℝ)^2-|(k:ℝ)|) ≤ (a+L*k)^2-a^2 := by
  rcases le_total 0 (k:ℝ) with hk | hk
  · rw [abs_of_nonneg hk]
    have h := mul_nonneg (show 0 ≤ a+L/2 by linarith [(abs_le.mp ha).1])
      (mul_nonneg (show 0 ≤ L by linarith) hk)
    nlinarith
  · rw [abs_of_nonpos hk]
    have h := mul_nonneg (show 0 ≤ L/2-a by linarith [(abs_le.mp ha).2])
      (mul_nonneg (show 0 ≤ L by linarith) (neg_nonneg.mpr hk))
    nlinarith

theorem scalar_heat_comparison (L a : ℝ) (hL : 100 ≤ L) (ha : |a| ≤ L/2)
    (β : Duration) (hβ : β.val ≤ 6) (k : ℤ) :
    Real.exp (-(a+L*k)^2/(4*β.val)) ≤
      Real.exp (-a^2/(4*β.val))*latticeMajorant k := by
  rw [latticeMajorant, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hβpos := β.property
  have hden : 0 < 4*β.val := by positivity
  have hgap := shifted_square_gap L a hL ha k
  have haux : (4*β.val)*(|(k:ℝ)|-1) ≤ L^2*((k:ℝ)^2-|(k:ℝ)|) := by
    by_cases hk : k = 0
    · subst k
      norm_num
      linarith
    · have habs : 1 ≤ |(k:ℝ)| := by
        exact_mod_cast (Int.one_le_abs hk)
      have hL2 : 24 ≤ L^2 := by nlinarith
      have he : L^2*((k:ℝ)^2-|(k:ℝ)|) =
          (L^2*|(k:ℝ)|)*(|(k:ℝ)|-1) := by
        nlinarith [sq_abs (k:ℝ)]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr habs)]
  have hg : (4*β.val)*(|(k:ℝ)|-1) ≤ (a+L*k)^2-a^2 := haux.trans hgap
  calc
    _ ≤ (-a^2+(4*β.val)*(1-|(k:ℝ)|))/(4*β.val) :=
      (div_le_div_iff_of_pos_right hden).mpr (by linarith)
    _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hden.ne']

theorem nearest_heat_sum (L : Length) (hL : 100 ≤ L.val) (β : Duration)
    (hβ : β.val ≤ 6) (d : R3) (hd : ∀ c, |d c| ≤ L.val/2) :
    (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity β (d+L.val • integerVector k))) ≤
      ENNReal.ofReal (latticeSum^3)*ENNReal.ofReal (heatDensity β d) := by
  have hf (k : Fin 3 → ℤ) :
      ENNReal.ofReal (heatDensity β (d+L.val • integerVector k)) ≤
        ENNReal.ofReal (heatDensity β d)*∏ c, ENNReal.ofReal (latticeMajorant (k c)) := by
    simp only [F2SAN009.heatDensity_factor, mul_assoc]
    apply mul_le_mul_right
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro c _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (scalar_heat_comparison L.val (d c) hL (hd c) β hβ (k c))
  calc
    _ ≤ ∑' k : Fin 3 → ℤ,
        ENNReal.ofReal (heatDensity β d)*∏ c, ENNReal.ofReal (latticeMajorant (k c)) :=
      ENNReal.tsum_le_tsum hf
    _ = ENNReal.ofReal (heatDensity β d)*(ENNReal.ofReal latticeSum)^3 := by
      rw [ENNReal.tsum_mul_left,
        PATH009.lattice_product_sum 3 (fun k => ENNReal.ofReal (latticeMajorant k))]
      have hnonneg : ∀ k, 0 ≤ latticeMajorant k := fun _ => (Real.exp_pos _).le
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg latticeMajorant_summable]
      rfl
    _ = _ := by rw [ENNReal.ofReal_pow latticeSum_pos.le]; ac_rfl

theorem nearest_winding_mass (L : Length) (hL : 100 ≤ L.val) (β : Duration)
    (hβ : β.val ≤ 6) (y z : R3) (k₀ : Fin 3 → ℤ)
    (hk : ∀ c, |(z+L.val • integerVector k₀-y) c| ≤ L.val/2) :
    freeBridge (.torus L) 1 β.val (fun _ => y) (fun _ => z) univ ≤
      ENNReal.ofReal (latticeSum^3)*
        endpointWeight 1 β (fun _ => y) (fun _ => z+L.val • integerVector k₀) := by
  have hdur : duration β.val = β := by
    apply Subtype.ext
    simp [duration, β.property]
  simp only [freeBridge, hdur, Measure.sum_apply _ MeasurableSet.univ,
    F2SAN009.euclideanBridge_mass, endpointWeight, Fin.prod_univ_one, liftedEndpoint]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).symm.tsum_eq]
  change (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity β (z+L.val • integerVector k-y))) ≤ _
  rw [← (Equiv.addRight k₀).tsum_eq]
  have he (k : Fin 3 → ℤ) : z+L.val • integerVector (k+k₀)-y =
      (z+L.val • integerVector k₀-y)+L.val • integerVector k := by
    ext c
    simp [integerVector]
    ring
  change (∑' k : Fin 3 → ℤ,
    ENNReal.ofReal (heatDensity β (z+L.val • integerVector (k+k₀)-y))) ≤ _
  simp_rw [he]
  exact nearest_heat_sum L hL β hβ _ hk

end SFLean.Full.W.AMM14

module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.LTX030.Gaussian

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open OAI.HardSphere.GaussianPacking

theorem sqrt_inv_cube (u : ℝ) (hu : 0 < u) :
    (Real.sqrt u⁻¹)^3 = u^(-3/2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.mpr hu.le), ← Real.rpow_neg_eq_inv_rpow]
  norm_num

theorem heatDensity_eq_density (β : Duration) (d : R3) :
    heatDensity β d = OAI.HardSphere.GaussianPacking.density
      ((4*β.val)⁻¹) (fun c => d c) := by
  have hβ := β.property
  have hp : 0 < 4*Real.pi*β.val := by positivity
  have he : (4*β.val)⁻¹/Real.pi = (4*Real.pi*β.val)⁻¹ := by
    field_simp
  have hc : (Real.sqrt ((4*β.val)⁻¹/Real.pi))^3 =
      (4*Real.pi*β.val)^(-3/2 : ℝ) := by
    rw [he, sqrt_inv_cube _ hp]
  unfold heatDensity OAI.HardSphere.GaussianPacking.density kernel square
  rw [hc, EuclideanSpace.real_norm_sq_eq]
  congr 1
  congr 1
  ring

theorem diagonal_image_sum_bound (L : Length) (u : ℝ) (hu : 0 < u) (x : R3) :
    (∑' k : Fin 3 → ℤ,
      ENNReal.ofReal (heatDensity (duration (3*u))
        (x + L.val • integerVector k - x))) ≤
      ENNReal.ofReal (packingConstant*((L.val^3)⁻¹ + u^(-3/2 : ℝ))) := by
  have hb : 0 < (4*(duration (3*u)).val)⁻¹ := by
    have := (duration (3*u)).property
    positivity
  have hpack := SFLean.Full.W.LTX030.separated_density_tsum
    (SFLean.Full.W.LTX030.latticePoint L 0) 0 hb L.property
    (SFLean.Full.W.LTX030.lattice_separated L 0)
  have he (k : Fin 3 → ℤ) :
      heatDensity (duration (3*u)) (x + L.val • integerVector k - x) =
        OAI.HardSphere.GaussianPacking.density ((4*(duration (3*u)).val)⁻¹)
          (0 - SFLean.Full.W.LTX030.latticePoint L 0 k) := by
    rw [heatDensity_eq_density]
    unfold OAI.HardSphere.GaussianPacking.density kernel square
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    simp [integerVector, SFLean.Full.W.LTX030.latticePoint]
  simp_rw [he]
  apply hpack.trans
  apply ENNReal.ofReal_le_ofReal
  have htime : (duration (3*u)).val = 3*u := by
    simp [duration, show 0 < 3*u by positivity]
  have hinv : (4*(duration (3*u)).val)⁻¹ ≤ u⁻¹ := by
    rw [htime]
    apply inv_anti₀ hu
    linarith
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt hinv) 3
  rw [sqrt_inv_cube u hu] at hs
  rw [inv_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hs _) packingConstant_pos.le

theorem freeBridge_diagonal_bound (L : Length) (u : ℝ) (hu : 0 < u) (x : R3) :
    freeBridge (.torus L) 1 (3*u) (fun _ => x) (fun _ => x) univ ≤
      ENNReal.ofReal (packingConstant*((L.val^3)⁻¹ + u^(-3/2 : ℝ))) := by
  rw [freeBridge, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [SFLean.Full.W.F2SAN009.euclideanBridge_mass, endpointWeight,
    Fin.prod_univ_one, liftedEndpoint]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).symm.tsum_eq]
  exact diagonal_image_sum_bound L u hu x

end SFLean.Full.W.AMM33

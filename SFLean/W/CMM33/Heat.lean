module

public import SFLean.W.AMM33.Support
public import SFLean.W.AMM15.Heat

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open OAI.HardSphere.GaussianPacking (packingConstant packingConstant_pos)

def heatConstant : ℝ := packingConstant + (12*Real.pi)^(-3/2 : ℝ)

theorem heatConstant_pos : 0 < heatConstant := by
  unfold heatConstant
  exact add_pos_of_pos_of_nonneg packingConstant_pos (by positivity)

theorem freeBridge_diagonal_bound (g : Geometry) (u : ℝ) (hu : 0 < u) (x : R3) :
    freeBridge g 1 (3*u) (fun _ => x) (fun _ => x) univ ≤
      ENNReal.ofReal (heatConstant*(heatCorrection g+u^(-3/2 : ℝ))) := by
  cases g with
  | torus L =>
    apply (AMM33.freeBridge_diagonal_bound L u hu x).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right
    · exact le_add_of_nonneg_right (by positivity)
    · exact add_nonneg (inv_nonneg.mpr (pow_nonneg L.property.le 3))
        (Real.rpow_nonneg hu.le _)
  | container U =>
    simp only [freeBridge, F2SAN009.euclideanBridge_mass, endpointWeight,
      Fin.prod_univ_one, sub_self]
    apply ENNReal.ofReal_le_ofReal
    rw [AMM15.heatDensity_scale 3 u (by norm_num) hu]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, heatCorrection, zero_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 4*Real.pi*3 = 12*Real.pi by ring]
    exact le_add_of_nonneg_left packingConstant_pos.le

theorem auxiliaryKernel_diagonal_bound (g : Geometry) (A : Finset Site) (n : ℕ)
    (u : ℝ) (hu : 0 < u) (x : R3) :
    auxiliaryKernel g A n (3*u) x x ≤
      (neighborhood g A n).indicator
        (fun _ => ENNReal.ofReal
          (heatConstant*(heatCorrection g+u^(-3/2 : ℝ)))) x := by
  by_cases hx : x ∈ neighborhood g A n
  · rw [indicator_of_mem hx]
    exact (measure_mono (subset_univ _)).trans (freeBridge_diagonal_bound g u hu x)
  · rw [indicator_of_notMem hx, AMM33.auxiliaryKernel_zero_of_start _ _ _ _ _ _ hx]

end SFLean.Full.W.CMM33

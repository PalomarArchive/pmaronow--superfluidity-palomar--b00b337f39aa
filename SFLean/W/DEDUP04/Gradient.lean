module

public import SFLean.W.DEDUP04.Normalization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP04
open SFLean.Full.W.THW036

theorem normalized_energy_estimate {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j)
    (hm : 3/4 ≤ fiberMass g r w X)
    (hd : ∀ᵐ y ∂pointLaw g,
      DifferentiableAt ℝ (rawInsertion g r w j) (Fin.cons y X))
    (hi : ∀ p : Direction (j+1), Integrable (fun y =>
      rawCoordinate g r w j p (Fin.cons y X)^2) (pointLaw g)) :
    (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
      (fun Y : Config (j+1) => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
      (Fin.cons y X)) ∧
    (∀ p : Direction (j+1), Integrable (fun y => ‖derivative (j+1)
      (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) p
      (Fin.cons y X)‖^2) (pointLaw g)) ∧
    (∑ p : Direction (j+1), ∫ y, ‖derivative (j+1)
      (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) p
      (Fin.cons y X)‖^2 ∂pointLaw g) ≤
      2 * ∑ p : Direction (j+1), ∫ y,
        rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g := by
  obtain ⟨hnd, hcoord⟩ := normalized_coordinate_estimate g hr w hw X hm hd hi
  refine ⟨hnd, fun p => (hcoord p).1, ?_⟩
  calc
    _ ≤ ∑ p : Direction (j+1),
        (∫ y, rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g) /
          fiberMass g r w X := Finset.sum_le_sum (fun p _ => (hcoord p).2)
    _ = (∑ p : Direction (j+1), ∫ y,
        rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g) / fiberMass g r w X :=
      (Finset.sum_div _ _ _).symm
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < fiberMass g r w X)]
      have hn : 0 ≤ ∑ p : Direction (j+1), ∫ y,
          rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g :=
        Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
      nlinarith

theorem NormalizationGradientStatement_of_rawEnergy
    (hraw : RawCutoffEnergyStatement) :
    SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := by
  obtain ⟨K, hK, hraw⟩ := hraw
  intro C0 _hC0
  refine ⟨max C0 (2*K), le_max_left _ _, ?_⟩
  intro g hg hmass r w hr hw j k hsmall
  filter_upwards [hraw g hg r w hr hw j] with X hX
  intro hocc
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hk : 0 ≤ k := (Nat.cast_nonneg (localOccupancy g r w X)).trans hocc
  have hsmall0 : C0 * w.bound * k * r^3 ≤ 1/4 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C0 (2*K)) hb) hk) (pow_nonneg hr.le 3)
  have hm := (hmass r w hr hw j k hsmall0 X hocc).2
  obtain ⟨hnd, hni, hne⟩ := normalized_energy_estimate g hr w hw X hm hX.1 hX.2.1
  refine ⟨normalizedOrbital_sq_integrable g r w hw X,
    normalizedOrbital_sq_integral_eq_one g r w X hm, hnd, hni, ?_⟩
  have hcost : 0 ≤ w.cost :=
    (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans
      hw.2.2.2.2.2.2.2
  have hscale : 0 ≤ w.cost+w.bound*k*r := add_nonneg hcost (by positivity)
  have he := hX.2.2
  have hlocal : w.cost + w.bound * localOccupancy g r w X * r ≤
      w.cost + w.bound*k*r := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hocc hb) hr.le) _
  calc
    _ ≤ 2 * ∑ p : Direction (j+1), ∫ y,
        rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g := hne
    _ ≤ 2*(K*(w.cost + w.bound*localOccupancy g r w X*r)) :=
      mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ (2*K)*(w.cost+w.bound*k*r) := by
      nlinarith [mul_le_mul_of_nonneg_left hlocal (by linarith : 0 ≤ K)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C0 (2*K)) hscale

end SFLean.Full.W.DEDUP04

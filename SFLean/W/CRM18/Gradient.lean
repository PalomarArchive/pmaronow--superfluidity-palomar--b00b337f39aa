module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.DEDUP04.Gradient
public import SFLean.W.DEDUP04.RawEstimate

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CRM18
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM
open SFLean.Full.Contrib.DEDUP04
open SFLean.Full.W.THW036

/-- The raw cutoff estimate and normalization contraction give a common constant. -/
theorem NormalizationGradientStatement_holds :
    SFLean.Full.Contrib.CRM.NormalizationGradientStatement := by
  obtain ⟨K, hK, hraw⟩ := SFLean.Full.W.DEDUP04.RawCutoffEnergyStatement_holds
  refine ⟨2*K, by linarith, ?_⟩
  intro C0 _hC0 g hg hmass r w hr hw j k hsmall
  filter_upwards [hraw g hg r w hr hw j] with X hX
  intro hocc
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hk : 0 ≤ k := (Nat.cast_nonneg (localOccupancy g r w X)).trans hocc
  have hsmall0 : C0*w.bound*k*r^3 ≤ 1/4 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C0 (2*K)) hb) hk) (pow_nonneg hr.le 3)
  have hm := (hmass r w hr hw j k hsmall0 X hocc).2
  obtain ⟨hnd, hni, hne⟩ :=
    SFLean.Full.W.DEDUP04.normalized_energy_estimate g hr w hw X hm hX.1 hX.2.1
  refine ⟨normalizedOrbital_sq_integrable g r w hw X,
    normalizedOrbital_sq_integral_eq_one g r w X hm, hnd, hni, ?_⟩
  have hcost : 0 ≤ w.cost :=
    (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans
      hw.2.2.2.2.2.2.2
  have hscale : 0 ≤ w.cost+w.bound*k*r := add_nonneg hcost (by positivity)
  have hlocal : w.cost+w.bound*localOccupancy g r w X*r ≤ w.cost+w.bound*k*r :=
    add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hocc hb) hr.le) _
  calc
    _ ≤ 2 * ∑ p : Direction (j+1), ∫ y,
        rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g := hne
    _ ≤ 2*(K*(w.cost+w.bound*localOccupancy g r w X*r)) :=
      mul_le_mul_of_nonneg_left hX.2.2 (by norm_num)
    _ ≤ (2*K)*(w.cost+w.bound*k*r) := by
      nlinarith [mul_le_mul_of_nonneg_left hlocal (by linarith : 0 ≤ K)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C0 (2*K)) hscale

end SFLean.Full.W.CRM18

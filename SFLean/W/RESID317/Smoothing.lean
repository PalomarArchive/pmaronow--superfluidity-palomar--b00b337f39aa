module

public import SFLean.W.RESID317.Heat
public import SFLean.W.THW005.FormPair
public import SFLean.W.ACAL36.Heat
public import SFLean.Full.Contrib.RESID05.Columns

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID317

open SFLean.Full.Thermal.Energy SFLean.Full.Fix2.THM1

theorem weakEigenvector_zero_kinetic {g : Geometry} {r : ℝ} {j : ℕ}
    {E : ℝ} {u : Jet g j}
    (hu : weakEigenvector g r j (fun _ => 0) E u) (hn : ‖u.1‖ = 1) :
    kinetic u = E := by
  have h := hu.2 u hu.1
  rw [THW005.formPair_self, inner_self_eq_norm_sq_to_K, hn] at h
  have h' : fieldEnergy (fun _ => 0) u = E := by
    exact_mod_cast (by simpa using h)
  simpa [fieldEnergy, potential, particleSum] using h'

theorem jet_norm_le_one_add_kinetic {g : Geometry} {j : ℕ} (u : Jet g j)
    (hn : ‖u.1‖ = 1) : ‖u‖ ≤ 1 + kinetic u := by
  rw [Prod.norm_def, hn]
  apply max_le
  · linarith [kinetic_nonneg u]
  · apply (pi_norm_le_iff_of_nonneg (by linarith [kinetic_nonneg u])).mpr
    intro p
    have h : ‖u.2 p‖ ^ 2 ≤ kinetic u :=
      Finset.single_le_sum (fun q _ => sq_nonneg ‖u.2 q‖) (Finset.mem_univ p)
    nlinarith [kinetic_nonneg u, norm_nonneg (u.2 p)]

theorem polynomial_exp_bound {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-2 * a * x) ≤
      (1 + a⁻¹) * Real.exp (-a * x) := by
  have he : 1 ≤ Real.exp (a * x) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hx)
  have hxx : x ≤ a⁻¹ * Real.exp (a * x) := by
    rw [inv_mul_eq_div, le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a * x)]
  have hb : 1 + x ≤ (1 + a⁻¹) * Real.exp (a * x) := by nlinarith
  calc
    _ ≤ ((1 + a⁻¹) * Real.exp (a * x)) * Real.exp (-2 * a * x) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem zeroField_exp_summable (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hd : GibbsCertificationStatementV2 p d)
    (T : ℝ) (hT : 0 < T) :
    Summable (fun k => Real.exp
      (-(spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal / T)) := by
  have hf := (hd.1 p.N hp.2.1 hd.2.2.2.2 _ ACAL36.zeroField_bounded).1
  have ht := zeroField_partition_ne_top p hp hd.2.2.2.2 T hT
  have hw (k : ℕ) := THW024.heatWeight_of_finite (T := T) (hf k).2 (hf k).1
  simp only [partition, ite_eq_right (Nat.ne_of_gt hp.2.1)] at ht
  change (∑' k, heatWeight T
    (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k)) ≠ ⊤ at ht
  have hs : (∑' k, ENNReal.ofReal (Real.exp
      (-(spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal / T))) ≠ ⊤ := by
    simpa only [hw] using ht
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.summable_toReal hs

theorem GibbsRootJetSummabilityStatement_holds :
    SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement := by
  intro p d hp hd
  let E : ℕ → ℝ := fun k =>
    (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal
  have hb := hd.1 p.N hp.2.1 hd.2.2.2.2 _ ACAL36.zeroField_bounded
  have hZ := (hd.2.2.1 p.N hd.2.2.2.2 _ ACAL36.zeroField_bounded).1
  have hZpos : 0 < (partition p p.N (fun _ => 0)).toReal :=
    ENNReal.toReal_pos hZ.1 hZ.2
  have hrootpos : 0 < Real.sqrt (partition p p.N (fun _ => 0)).toReal :=
    Real.sqrt_pos.mpr hZpos
  have hnorm (k : ℕ) : ‖(d.eigenjet p.N (fun _ => 0) k).1‖ = 1 := hb.2.2.1.norm_eq_one k
  have henergy (k : ℕ) : kinetic (d.eigenjet p.N (fun _ => 0) k) = E k :=
    weakEigenvector_zero_kinetic (hb.2.1 k) (hnorm k)
  have hE (k : ℕ) : 0 ≤ E k := by
    rw [← henergy]
    exact kinetic_nonneg _
  have hv (k : ℕ) : ‖(gibbs p d p.N (fun _ => 0)).vector k‖ ≤ 1 + E k := by
    simpa only [gibbs, henergy] using
      jet_norm_le_one_add_kinetic (d.eigenjet p.N (fun _ => 0) k) (hnorm k)
  have hw (k : ℕ) : Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) =
      Real.exp (-E k / (2 * p.T)) /
        Real.sqrt (partition p p.N (fun _ => 0)).toReal := by
    have hh := THW024.heatWeight_of_finite (T := p.T) (hb.1 k).2 (hb.1 k).1
    simp only [gibbs, ite_eq_right (Nat.ne_of_gt hp.2.1), hh,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.sqrt_div (Real.exp_nonneg _),
      ← Real.exp_half]
    congr 2
    dsimp only [E]
    ring
  let a : ℝ := (4 * p.T)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith [hp.2.2.2.1])
  have hsum : Summable (fun k => Real.exp (-a * E k)) := by
    simpa only [a, E, div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using
      zeroField_exp_summable p d hp hd (4 * p.T) (by linarith [hp.2.2.2.1])
  have hmajor : Summable (fun k =>
      ((1 + a⁻¹) / Real.sqrt (partition p p.N (fun _ => 0)).toReal) *
        Real.exp (-a * E k)) := hsum.mul_left _
  apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hmajor
  rw [hw]
  have hbnd := polynomial_exp_bound ha (hE k)
  have hexp : -E k / (2 * p.T) = -2 * a * E k := by
    dsimp only [a]
    field_simp
    ring
  calc
    _ ≤ (Real.exp (-E k / (2 * p.T)) /
        Real.sqrt (partition p p.N (fun _ => 0)).toReal) * (1 + E k) :=
      mul_le_mul_of_nonneg_left (hv k) (by positivity)
    _ = ((1 + E k) * Real.exp (-2 * a * E k)) /
        Real.sqrt (partition p p.N (fun _ => 0)).toReal := by rw [hexp]; ring
    _ ≤ ((1 + a⁻¹) * Real.exp (-a * E k)) /
        Real.sqrt (partition p p.N (fun _ => 0)).toReal :=
      div_le_div_of_nonneg_right hbnd hrootpos.le
    _ = _ := by ring

end SFLean.Full.W.RESID317

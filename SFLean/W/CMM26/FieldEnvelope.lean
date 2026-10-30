module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM26.FieldEnvelope

@[expose] public section

noncomputable section
open scoped BigOperators Topology

namespace SFLean.Full.W.CMM26
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.AMM26

theorem FieldEnvelopeStatement_holds : SFLean.Full.Contrib.CMM.FieldEnvelopeStatement := by
  classical
  intro a ha x
  let w : Fin (a.nstar + 1) → ℝ := fun n => eta a.constants a.q a.event a.lam n
  let p : Fin (a.nstar + 1) → R3 → ℝ := fun n => cutoff a.q.geometry a.sites n
  let B : ℝ := ∑ n : Fin (a.nstar + 1), w n *
    (neighborhood a.q.geometry a.sites n).indicator (fun _ => 1) x
  let S : ℝ := ∑ n : Fin (a.nstar + 1), w n * p n x ^ 2
  have hq : basicRanges a.q := ha.2.1
  have hA : a.sites.Nonempty := ha.2.2.2.2.2.1
  have hw (n : Fin (a.nstar + 1)) : 0 ≤ w n :=
    F2SAN005.geometry_weight_nonneg a ha n
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (sq_nonneg _)
  have hSB : S ≤ B := Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (cutoff_sq_le_indicator a.q.geometry a.sites n x) (hw n)
  have hB : 0 ≤ B := hS.trans hSB
  have hd : 0 < delta a.q := F2SAN005.valid_delta_pos a ha
  have hd2 : delta a.q ≤ 2 := by
    have ht : a.q.t ≤ 1 := hq.2.2.2.2.2.2.2.1
    dsimp [delta]
    linarith
  have hnorm : colorNormalization a.constants a.q a.event a.lam a.sites a.nstar x =
      (1 / 2 : ℝ) * Real.log (1 + S) := by
    rw [normalization_eq_fin]
  have hn0 : 0 ≤ colorNormalization a.constants a.q a.event a.lam a.sites a.nstar x := by
    rw [hnorm]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hnB : 2 * colorNormalization a.constants a.q a.event a.lam a.sites a.nstar x ≤ B := by
    rw [hnorm]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + S)
    linarith
  have hgrad :
      ‖fderiv ℝ (colorNormalization a.constants a.q a.event a.lam a.sites a.nstar) x‖ ^ 2
        ≤ B := by
    rw [normalization_eq_fin]
    exact localized_log_gradient w hw p
      (fun n => cutoff_lipschitz a.q.geometry a.sites hA n)
      (fun n => neighborhood a.q.geometry a.sites n)
      (fun n y hy => cutoff_zero_near a.q.geometry a.sites n y hy) x
  change 0 ≤ 2 * colorNormalization a.constants a.q a.event a.lam a.sites a.nstar x /
      delta a.q +
    3 * ‖fderiv ℝ (colorNormalization a.constants a.q a.event a.lam a.sites a.nstar) x‖ ^ 2 ∧
    2 * colorNormalization a.constants a.q a.event a.lam a.sites a.nstar x / delta a.q +
    3 * ‖fderiv ℝ (colorNormalization a.constants a.q a.event a.lam a.sites a.nstar) x‖ ^ 2 ≤
      (100 / delta a.q) * B
  constructor
  · positivity
  · calc
      _ ≤ B / delta a.q + 3 * B := add_le_add
        (div_le_div_of_nonneg_right hnB hd.le)
        (mul_le_mul_of_nonneg_left hgrad (by norm_num))
      _ ≤ (100 / delta a.q) * B := by
        have hnum : (1 + 3 * delta a.q) * B ≤ 100 * B := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hd2) hB]
        convert (div_le_div_of_nonneg_right hnum hd.le) using 1 <;> field_simp

end SFLean.Full.W.CMM26

module

public import SFLean.W.AMM26.Cutoffs
public import SFLean.W.AMM26.LogQuadratic

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Set Filter

namespace SFLean.Full.W.AMM26
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem normalization_eq_fin (k : KernelConstants) (q : Parameters) (E : Event)
    (lam : ℝ) (A : Finset Site) (nstar : ℕ) :
    colorNormalization k q E lam A nstar =
      fun x => (1 / 2 : ℝ) * Real.log (1 + ∑ n : Fin (nstar + 1),
        eta k q E lam n * cutoff q.geometry A n x ^ 2) := by
  funext x
  simp only [colorNormalization, ← Fin.sum_univ_eq_sum_range
    (fun n => eta k q E lam n * cutoff q.geometry A n x ^ 2)]

theorem cutoff_sq_le_indicator (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3) :
    cutoff g A n x ^ 2 ≤ (neighborhood g A n).indicator (fun _ => 1) x := by
  classical
  by_cases hx : x ∈ neighborhood g A n
  · rw [Set.indicator_of_mem hx]
    have h0 := F2SAN005.cutoff_nonneg g A n x
    have h1 := F2SAN005.cutoff_le_one g A n x
    nlinarith
  · simp [F2SAN005.cutoff_eq_zero_of_not_mem g A n x hx, hx]

theorem FieldEnvelopeStatement_holds : SFLean.Full.Contrib.AMM.FieldEnvelopeStatement := by
  classical
  intro a ha x
  let q := SFLean.Full.Contrib.SUPT.native a.q
  let A := sites a.q a.A
  let w : Fin (a.nstar + 1) → ℝ := fun n => eta a.k q a.E a.lam n
  let p : Fin (a.nstar + 1) → R3 → ℝ := fun n => cutoff q.geometry A n
  let B : ℝ := ∑ n : Fin (a.nstar + 1), w n *
    (neighborhood q.geometry A n).indicator (fun _ => 1) x
  let S : ℝ := ∑ n : Fin (a.nstar + 1), w n * p n x ^ 2
  have hP := ha.2.2
  have hq : basicRanges q := hP.2.1
  have hA : A.Nonempty := hP.2.2.2.2.2.1
  have hw (n : Fin (a.nstar + 1)) : 0 ≤ w n :=
    F2SAN005.geometry_weight_nonneg a.pathJob hP n
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (sq_nonneg _)
  have hSB : S ≤ B := Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (cutoff_sq_le_indicator q.geometry A n x) (hw n)
  have hB : 0 ≤ B := hS.trans hSB
  have hd : 0 < delta q := F2SAN005.valid_delta_pos a.pathJob hP
  have hd2 : delta q ≤ 2 := by
    have ht : q.t ≤ 1 := hq.2.2.2.2.2.2.2.1
    dsimp [delta]
    linarith
  have hnorm : colorNormalization a.k q a.E a.lam A a.nstar x =
      (1 / 2 : ℝ) * Real.log (1 + S) := by
    rw [normalization_eq_fin]
  have hn0 : 0 ≤ colorNormalization a.k q a.E a.lam A a.nstar x := by
    rw [hnorm]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hnB : 2 * colorNormalization a.k q a.E a.lam A a.nstar x ≤ B := by
    rw [hnorm]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + S)
    linarith
  have hgrad : ‖fderiv ℝ (colorNormalization a.k q a.E a.lam A a.nstar) x‖ ^ 2 ≤ B := by
    rw [normalization_eq_fin]
    exact localized_log_gradient w hw p (fun n => cutoff_lipschitz q.geometry A hA n)
      (fun n => neighborhood q.geometry A n)
      (fun n y hy => cutoff_zero_near q.geometry A n y hy) x
  change 0 ≤ 2 * colorNormalization a.k q a.E a.lam A a.nstar x / delta q +
    3 * ‖fderiv ℝ (colorNormalization a.k q a.E a.lam A a.nstar) x‖ ^ 2 ∧
    2 * colorNormalization a.k q a.E a.lam A a.nstar x / delta q +
    3 * ‖fderiv ℝ (colorNormalization a.k q a.E a.lam A a.nstar) x‖ ^ 2 ≤
      (100 / delta q) * B
  constructor
  · positivity
  · calc
      _ ≤ B / delta q + 3 * B := add_le_add
        (div_le_div_of_nonneg_right hnB hd.le)
        (mul_le_mul_of_nonneg_left hgrad (by norm_num))
      _ ≤ (100 / delta q) * B := by
        have hnum : (1 + 3 * delta q) * B ≤ 100 * B := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hd2) hB]
        convert (div_le_div_of_nonneg_right hnum hd.le) using 1 <;> field_simp

end SFLean.Full.W.AMM26

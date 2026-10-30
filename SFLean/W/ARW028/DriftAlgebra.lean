module

public import SFLean.Full.Area.PartitionNodes
public import SFLean.Full.Area.AlgebraProofs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SFLean.Full.W.ARW028
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem cross_add_left (x y z : R3) : cross3 (x+y) z = cross3 x z + cross3 y z := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, PiLp.add_apply]

theorem cross_smul_left (r : ℝ) (x y : R3) : cross3 (r • x) y = r • cross3 x y := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, PiLp.smul_apply]

theorem cross_sum_left {ι : Type*} (s : Finset ι) (f : ι → R3) (h : R3) :
    cross3 (∑ i ∈ s, f i) h = ∑ i ∈ s, cross3 (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross3, crossProduct]
  | @insert i s hi ih => simp [hi, cross_add_left, ih]

theorem continuous_cross_right (h : R3) : Continuous (fun x : R3 => cross3 x h) := by
  change Continuous (fun x : R3 => WithLp.toLp 2
    ![x 1*h 2-x 2*h 1, x 2*h 0-x 0*h 2, x 0*h 1-x 1*h 0])
  fun_prop

def driftBoundary (c : ℝ) (v h a : R3) (s : ℝ) (x : R3) : R3 :=
  (1/2 : ℝ) • cross3 (v-a) (s • h+c • x) + (c*s/2) • cross3 h x

theorem drift_edge (c s t : ℝ) (v h a x y : R3) :
    (1/2 : ℝ) • cross3 (v+s • h+c • x-a)
      ((v+t • h+c • y)-(v+s • h+c • x)) =
      c^2 • ((1/2 : ℝ) • cross3 x (y-x)) +
        (driftBoundary c v h a t y-driftBoundary c v h a s x) +
        c • cross3 (((t-s)/2) • (x+y)) h := by
  ext i
  fin_cases i <;>
    simp [driftBoundary, cross3, crossProduct, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply] <;> ring

theorem mesh_value (m k : ℕ) (hk : k ≤ 2^m) :
    (meshTime m k).val = (k : ℝ)/(2 : ℝ)^m := by
  apply min_eq_right
  apply (div_le_one (by positivity : (0 : ℝ) < 2^m)).mpr
  exact_mod_cast hk

theorem mesh_step (m k : ℕ) (hk : k < 2^m) :
    ((meshTime m (k+1)).val-(meshTime m k).val)/2 = ((2 : ℝ)^m)⁻¹*(1/2) := by
  rw [mesh_value m (k+1) (by omega), mesh_value m k (by omega)]
  push_cast
  ring

theorem drift_finite (m : ℕ) (c : ℝ) (v h a : R3) (w : Path) :
    singleLeftSum m a (driftPath c v h w) = c^2 • singleLeftSum m 0 w +
      (driftBoundary c v h a 1 (w oneTime)-driftBoundary c v h a 0 (w zeroTime)) +
      c • cross3 (trapezoidAverage m w) h := by
  classical
  have havg : (∑ k ∈ Finset.range (2^m),
      (((meshTime m (k+1)).val-(meshTime m k).val)/2) •
        (w (meshTime m k)+w (meshTime m (k+1)))) = trapezoidAverage m w := by
    unfold trapezoidAverage
    rw [show (∑ k : Fin (2^m), (1/2 : ℝ) •
        (w (meshTime m k.val)+w (meshTime m (k.val+1)))) =
        ∑ k ∈ Finset.range (2^m), (1/2 : ℝ) •
          (w (meshTime m k)+w (meshTime m (k+1))) from
      Fin.sum_univ_eq_sum_range (fun k => (1/2 : ℝ) •
        (w (meshTime m k)+w (meshTime m (k+1)))) (2^m), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mesh_step m k (Finset.mem_range.mp hk), smul_smul]
  unfold singleLeftSum
  simp only [driftPath, ContinuousMap.coe_mk, sub_zero, Finset.smul_sum]
  simp_rw [drift_edge]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [Finset.sum_range_sub (fun k => driftBoundary c v h a
      (meshTime m k).val (w (meshTime m k))) (2^m),
    ← cross_sum_left, havg,
    (mesh_endpoints m).1, (mesh_endpoints m).2]
  rfl

theorem sum_differences {n : ℕ} (f : Fin (n+1) → R3) :
    (∑ k : Fin n, (f k.succ-f k.castSucc)) = f (Fin.last n)-f 0 := by
  have hs := Fin.sum_univ_succ f
  have ht := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  rw [show (∑ k : Fin n, f k.succ) = (∑ k, f k)-f 0 from
    eq_sub_of_add_eq' hs.symm,
    show (∑ k : Fin n, f k.castSucc) = (∑ k, f k)-f (Fin.last n) from
    eq_sub_of_add_eq ht.symm]
  abel

end SFLean.Full.W.ARW028

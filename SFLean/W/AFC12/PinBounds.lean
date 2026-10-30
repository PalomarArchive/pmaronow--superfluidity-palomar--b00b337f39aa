module

public import SFLean.W.AFC.Basic
public import SFLean.Full.Contrib.AFC.Drift

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AFC12
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem intervalTime_distance_le (a b : ℝ) (u v : Time) :
    |(intervalTime a b u).val - (intervalTime a b v).val| ≤ |b-a| := by
  have hc (x y : ℝ) : |(clampTime x).val-(clampTime y).val| ≤ |x-y| := by
    change |min 1 (max 0 x)-min 1 (max 0 y)| ≤ |x-y|
    calc
      _ ≤ max |(1 : ℝ)-1| |max 0 x-max 0 y| := abs_min_sub_min_le_max _ _ _ _
      _ = |max 0 x-max 0 y| := by simp
      _ ≤ max |(0 : ℝ)-0| |x-y| := abs_max_sub_max_le_max _ _ _ _
      _ = |x-y| := by simp
  have huv : |u.val-v.val| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [u.property.1, u.property.2, v.property.1, v.property.2]
  calc
    _ ≤ |((1-u.val)*a+u.val*b)-((1-v.val)*a+v.val*b)| := hc _ _
    _ = |u.val-v.val| * |b-a| := by
      rw [show ((1-u.val)*a+u.val*b)-((1-v.val)*a+v.val*b) =
        (u.val-v.val)*(b-a) by ring, abs_mul]
    _ ≤ 1 * |b-a| := mul_le_mul_of_nonneg_right huv (abs_nonneg _)
    _ = _ := one_mul _

theorem pin_difference (y z : R3) (w : SinglePath) (u v : Time) :
    pin y z w u-pin y z w v = (w u-w v) +
      (u.val-v.val) • ((z-y)-(w oneTime-w zeroTime)) := by
  dsimp [pin]
  module

theorem pin_slope_le (y z : R3) (w : SinglePath) {L D : ℝ}
    (hyz : ‖z-y‖ ≤ L) (hw : pathDiameter w ≤ D) :
    ‖(z-y)-(w oneTime-w zeroTime)‖ ≤ L+D := by
  calc
    _ ≤ ‖z-y‖+‖w oneTime-w zeroTime‖ := norm_sub_le _ _
    _ ≤ L+D := add_le_add hyz ((SFLean.Full.W.AFC.norm_sub_le_diameter w _ _).trans hw)

theorem pin_diameter_le (y z : R3) (w : SinglePath) (a b K : ℝ)
    (hK : 0 ≤ K) (hslope : ‖(z-y)-(w oneTime-w zeroTime)‖ ≤ K) :
    diameterOn a b (pin y z w) ≤ diameterOn a b w + |b-a| * K := by
  apply (ContinuousMap.norm_le _ (by
    exact add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) hK))).mpr
  intro p
  change |‖pin y z w (intervalTime a b p.1)-pin y z w (intervalTime a b p.2)‖| ≤ _
  rw [abs_norm, pin_difference]
  have hw : ‖w (intervalTime a b p.1)-w (intervalTime a b p.2)‖ ≤
      diameterOn a b w := by
    have h := (⟨fun uv : Time × Time =>
      ‖w (intervalTime a b uv.1)-w (intervalTime a b uv.2)‖, by
        unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ)).norm_coe_le_norm p
    change |‖w (intervalTime a b p.1)-w (intervalTime a b p.2)‖| ≤ diameterOn a b w at h
    simpa only [abs_norm] using h
  calc
    _ ≤ ‖w (intervalTime a b p.1)-w (intervalTime a b p.2)‖+
        ‖((intervalTime a b p.1).val-(intervalTime a b p.2).val) •
          ((z-y)-(w oneTime-w zeroTime))‖ := norm_add_le _ _
    _ = ‖w (intervalTime a b p.1)-w (intervalTime a b p.2)‖+
        |(intervalTime a b p.1).val-(intervalTime a b p.2).val| *
          ‖(z-y)-(w oneTime-w zeroTime)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ diameterOn a b w + |b-a| * K :=
      add_le_add hw (mul_le_mul (intervalTime_distance_le a b p.1 p.2) hslope
        (norm_nonneg _) (abs_nonneg _))

theorem pin_mesh_le (q : Parameters) (y z : R3) (w : SinglePath) (K : ℝ)
    (hr : 0 < radius q) (hK : 0 ≤ K)
    (hslope : ‖(z-y)-(w oneTime-w zeroTime)‖ ≤ K) (j : Fin (meshCount q)) :
    meshOscillation q j (pin y z w) ≤
      meshOscillation q j w+K/((meshCount q : ℝ)*radius q) := by
  have h := pin_diameter_le y z w ((j : ℝ)/meshCount q)
    (((j : ℝ)+1)/meshCount q) K hK hslope
  have hlen : |((j : ℝ)+1)/meshCount q-(j : ℝ)/meshCount q| =
      1/(meshCount q : ℝ) := by
    rw [show ((j : ℝ)+1)/meshCount q-(j : ℝ)/meshCount q =
      1/(meshCount q : ℝ) by ring, abs_of_nonneg (by positivity)]
  rw [hlen] at h
  calc
    _ ≤ (diameterOn ((j : ℝ)/meshCount q) (((j : ℝ)+1)/meshCount q) w+
        (1/(meshCount q : ℝ))*K)/radius q := div_le_div_of_nonneg_right h hr.le
    _ = _ := by unfold meshOscillation; ring

end SFLean.Full.W.AFC12

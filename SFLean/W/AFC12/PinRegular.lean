module

public import SFLean.W.AFC12.PinBounds

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AFC12
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem meshOscillation_nonneg (q : Parameters) (j : Fin (meshCount q))
    (w : SinglePath) (hr : 0 < radius q) : 0 ≤ meshOscillation q j w :=
  div_nonneg (norm_nonneg _) hr.le

theorem PinRegularStatement_holds : SFLean.Full.Contrib.AFC.PinRegularStatement := by
  intro s q L hs hD hr ht hL _hscale hsmall y z w hyz hm hw
  let D : ℝ := density q^(1/12 : ℝ)
  let K : ℝ := 4*(L+D)
  have hDtwo : 2 ≤ D := hsmall.1
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hslope : ‖(z-y)-(w oneTime-w zeroTime)‖ ≤ K :=
    (pin_slope_le y z w hyz hw).trans (by dsimp [K]; linarith)
  have hmesh (j : Fin (meshCount q)) :
      meshOscillation q j (pin y z w) ≤ meshOscillation q j w+1 :=
    (pin_mesh_le q y z w K hr hK hslope j).trans (add_le_add le_rfl hsmall.2.1)
  have hcubic (j : Fin (meshCount q)) :
      (1+meshOscillation q j (pin y z w))^3 ≤ 8*meshCubic q j w := by
    have hnonneg := meshOscillation_nonneg q j w hr
    calc
      _ ≤ (2*(1+meshOscillation q j w))^3 :=
        pow_le_pow_left₀ (by linarith [meshOscillation_nonneg q j (pin y z w) hr])
          (by linarith [hmesh j]) 3
      _ = _ := by unfold meshCubic; ring
  have hC : 0 < s.Creg := hs.2.2.2.2.2.2
  have hwindow : 0 ≤ (density q)⁻¹/delta q := by
    apply div_nonneg
    · exact inv_nonneg.mpr (by linarith)
    · dsimp [delta]; positivity
  have hfirst := pin_diameter_le y z w 0 ((density q)⁻¹/delta q) K hK hslope
  have hlast := pin_diameter_le y z w (1-(density q)⁻¹/delta q) 1 K hK hslope
  rw [sub_zero, abs_of_nonneg hwindow] at hfirst
  rw [show 1-(1-(density q)⁻¹/delta q) = (density q)⁻¹/delta q by ring,
    abs_of_nonneg hwindow] at hlast
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have hj := hm.1 j
    have hb := hmesh j
    change meshOscillation q j (pin y z w) ≤ D
    change meshOscillation q j w ≤ D/2 at hj
    linarith
  · calc
      _ ≤ (meshCount q : ℝ)⁻¹ * ∑ j, 8*meshCubic q j w :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcubic j) (by positivity)
      _ = 8*((meshCount q : ℝ)⁻¹ * ∑ j, meshCubic q j w) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ 8*(s.Creg/16) := mul_le_mul_of_nonneg_left hm.2.1 (by norm_num)
      _ ≤ s.Creg := by linarith
  · have hd := hsmall.2.2
    change K*((density q)⁻¹/delta q) ≤ closeScale s q/16 at hd
    linarith [hm.2.2.1]
  · have hd := hsmall.2.2
    change K*((density q)⁻¹/delta q) ≤ closeScale s q/16 at hd
    linarith [hm.2.2.2]

end SFLean.Full.W.AFC12

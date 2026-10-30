module

public import SFLean.Full.Contrib.CSLB.Leaves
public import SFLean.W.LNX053.Packing

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CSLB
open SFLean.Full.Contrib.CSLB
open SFLean.Full.Defs.Paths SFLean.Full.Challenge.V2.Stiffness

theorem PackingStatement_holds : PackingStatement := by
  intro s hs
  let c : ℝ := 4*Real.pi/3
  let C : ℝ := c*(2*s.alpha0)^3
  have hα0 : 2 ≤ s.alpha0 := hs.1.1.1.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C+3, by linarith, ?_⟩
  intro q hq
  let V := SFLean.Full.Thermal.Slab.physicalVolume (SFLean.Full.Contrib.SUPC.native q).geometry
  let D := SFLean.Full.Contrib.SUPC.density q
  have hV : 0 < V := SFLean.Full.Contrib.SUPC.volume_pos q hq.1
  have hD0 : C+3 ≤ D := hq.2.2.2.2.2.1
  have hD : 0 < D := by linarith
  have hN : (q.N : ℝ) = D*V := (div_mul_cancel₀ _ hV.ne').symm
  have hα : 0 < q.alpha := by linarith [hq.2.2.1]
  have hαpow : q.alpha^3 ≤ (2*s.alpha0)^3 :=
    pow_le_pow_left₀ hα.le hq.2.2.2.1 3
  have hnum : c*q.alpha^3 < D^2 := by
    have hb := mul_le_mul_of_nonneg_left hαpow hc.le
    change c*q.alpha^3 ≤ C at hb
    nlinarith
  have hid : c*(q.alpha/D)^3*D = (c*q.alpha^3)/D^2 := by
    field_simp
  have hsmall : c*(q.alpha/D)^3*D < 1 := by
    rw [hid]
    exact (div_lt_one (sq_pos_of_pos hD)).mpr hnum
  have hpack : (q.N : ℝ)*c*(q.alpha/D)^3 < V := by
    rw [hN]
    nlinarith [mul_lt_mul_of_pos_right hsmall hV]
  have hvolume : V = (SFLean.Full.Contrib.SUPC.length q).val^3 *
      SFLean.Full.NCRI.size q.shape := SFLean.Full.Contrib.SUPC.volume_region q
  exact LNX053.PackingStatement_holds q.shape (SFLean.Full.Contrib.SUPC.length q)
    (q.alpha/D) q.N ⟨hq.1.1, hq.1.2.2.1, hq.1.2.1⟩ (div_pos hα hD)
    (by rw [← hvolume]; exact hpack)

end SFLean.Full.W.CSLB

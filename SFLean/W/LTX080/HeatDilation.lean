module

public import SFLean.Full.Torus.DilationNodes
public import Mathlib.Data.EReal.Operations

@[expose] public section

noncomputable section
open scoped ENNReal

namespace SFLean.Full.W.LTX080

open SFLean.Full.Operators

theorem heatWeight_rescale (t c : ℝ) (hc : 0 < c) (e : EReal) :
    heatWeight t ((c : EReal) * e) = heatWeight (t * c) e := by
  cases e with
  | bot => simp [heatWeight, EReal.coe_mul_bot_of_pos hc]
  | top => simp [heatWeight, EReal.coe_mul_top_of_pos hc]
  | coe e =>
    simp only [← EReal.coe_mul, heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot,
      ite_false, EReal.toReal_coe]
    congr 2
    ring

theorem freeEnergy_temperature_scale (T : Temperature) (s : Length) (Z : ℝ≥0∞) :
    freeEnergy T Z = s.val⁻¹ ^ 2 *
      freeEnergy ⟨s.val ^ 2 * T.val, mul_pos (sq_pos_of_pos s.property) T.property⟩ Z := by
  unfold freeEnergy
  split_ifs
  · field_simp [s.property.ne']
  · simp

theorem torusPartition_dilation (h : SFLean.Full.Torus.SpectralDilation)
    (N : ℕ) (L s : Length) (a : ℝ) (T : Temperature)
    (hN : 0 < N) (ha : 0 < a)
    (hne : SFLean.Full.Torus.configurationNonempty N L.val a) (θ : R3) :
    torusPartition N L a T θ =
      torusPartition N (SFLean.Full.Torus.scaledSide L s) (a / s.val)
        ⟨s.val ^ 2 * T.val, mul_pos (sq_pos_of_pos s.property) T.property⟩ θ := by
  unfold torusPartition partition heatSum
  apply tsum_congr
  intro k
  rw [h N L s a hN ha hne θ k,
    heatWeight_rescale T.val⁻¹ (s.val⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr s.property))]
  congr 1
  simp only [mul_inv_rev, inv_pow]

theorem freeEnergyDilation_of_spectralDilation (h : SFLean.Full.Torus.SpectralDilation) :
    SFLean.Full.Torus.FreeEnergyDilationStatement := by
  intro N L a s T hN hL ha hs hT hne θ
  have hST : 0 < s ^ 2 * T := mul_pos (sq_pos_of_pos hs) hT
  have hLS : 0 < L / s := div_pos hL hs
  rw [SFLean.Full.Torus.physicalFreeEnergy, dite_eq_left ⟨hL, hT⟩,
    SFLean.Full.Torus.physicalFreeEnergy, dite_eq_left ⟨hLS, hST⟩]
  unfold torusFreeEnergy torusFreeEnergyVector
  rw [torusPartition_dilation h N ⟨L, hL⟩ ⟨s, hs⟩ a ⟨T, hT⟩ hN ha hne]
  exact freeEnergy_temperature_scale ⟨T, hT⟩ ⟨s, hs⟩ _

theorem HeatDilationStatement_holds : SFLean.Full.Torus.HeatDilationStatement := by
  intro _htrace h
  exact freeEnergyDilation_of_spectralDilation h

end SFLean.Full.W.LTX080

module

public import SFLean.Full.NCRI.LocalNodes
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX046
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem bridgeLaw_probability (t : Duration) (y z : R3) :
    IsProbabilityMeasure (bridgeLaw t y z) := by
  let := (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1 t
    (fun _ => y) (fun _ => z)).1
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
  infer_instance

theorem heatDensity_le_free (t : Duration) (d : R3) :
    SFLean.Full.Defs.Paths.heatDensity t d ≤
      (4*Real.pi*t.val) ^ (-(3/2) : ℝ) := by
  unfold SFLean.Full.Defs.Paths.heatDensity
  rw [neg_div]
  have h : Real.exp (-‖d‖^2/(4*t.val)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (by norm_num) t.property.le)
  apply mul_le_of_le_one_right
  · exact Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) t.property.le) _
  · exact h

theorem row_mass_upper (p : Parameters) (E : Exposed p) (i j : Row p) :
    rowKernel p E i j univ ≤
      ENNReal.ofReal ((8*Real.pi*p.t.val) ^ (-(3/2) : ℝ)) := by
  let := bridgeLaw_probability (delta p) (E.1.1 i) (E.1.2 j)
  calc
    rowKernel p E i j univ ≤ bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) univ :=
      Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity (delta p)
        (E.1.2 j-E.1.1 i)) := by simp [bridgeMeasure]
    _ ≤ ENNReal.ofReal ((4*Real.pi*(delta p).val) ^ (-(3/2) : ℝ)) :=
      ENNReal.ofReal_le_ofReal (heatDensity_le_free _ _)
    _ = _ := by congr 2; dsimp [delta]; ring

theorem half_probability_bounds (p : Parameters) (E : Exposed p) (i j : Row p) (u : R3) :
    pMinus p E i u ≤ 1 ∧ pPlus p E j u ≤ 1 := by
  have hm := bridgeLaw_probability p.t (E.1.1 i) u
  have hp := bridgeLaw_probability p.t u (E.1.2 j)
  constructor
  · exact (measure_mono (subset_univ _)).trans_eq (measure_univ : bridgeLaw p.t (E.1.1 i) u univ = 1)
  · unfold pPlus
    split
    · exact (measure_mono (subset_univ _)).trans_eq (measure_univ : bridgeLaw p.t u (E.1.2 j) univ = 1)
    · exact bot_le

end SFLean.Full.W.LNX046

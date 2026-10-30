module

public import SFLean.Full.Thermal.Spatial.Filling
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Set

namespace SFLean.Full.W.THW060

theorem DifferentialBarrierStatement_holds :
    SFLean.Full.Thermal.Spatial.DifferentialBarrierStatement := by
  intro L a ha hcont hzero hderiv
  by_contra h
  have hlast : L 1 < a := lt_of_not_ge h
  let F : ℝ → ℝ := fun x => L x - a * x
  have hF : ContinuousOn F (Icc 0 1) :=
    hcont.sub (continuous_const.mul continuous_id).continuousOn
  have hFzero : F 0 = 0 := by simp [F, hzero]
  have hFone : F 1 < 0 := by dsimp [F]; linarith
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 by norm_num) hF
    (show F 1 / 2 ∈ Ioo (F 1) (F 0) by rw [hFzero]; constructor <;> linarith)
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) t).Nonempty from ⟨0, le_rfl, ht.1.le⟩)
    (hF.mono (Icc_subset_Icc_right ht.2.le))
  have hFc : F c < 0 := lt_of_le_of_lt (hmin ⟨ht.1.le, le_rfl⟩) (by rw [hFt]; linarith)
  have hcpos : 0 < c := by
    by_contra hcp
    have : c = 0 := le_antisymm (le_of_not_gt hcp) hc.1
    rw [this, hFzero] at hFc
    exact (lt_irrefl 0) hFc
  have hclt : c < 1 := lt_of_le_of_lt hc.2 ht.2
  have hLc : L c ≤ a := by
    have : a * c ≤ a := by nlinarith
    dsimp [F] at hFc
    linarith
  obtain ⟨v, hv, hbound⟩ := hderiv c ⟨hcpos, hclt⟩ hLc
  have hdF : HasDerivAt F (v - a) c := by
    convert hv.sub ((hasDerivAt_id c).const_mul a) using 1 <;> simp [F]
    funext x
    rfl
  have htangent : 0 - c ∈ posTangentConeAt (Icc 0 t) c :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) t).segment_subset hc ⟨le_rfl, ht.1.le⟩)
  have hnonneg := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    hdF.hasFDerivAt.hasFDerivWithinAt htangent
  change 0 ≤ (0 - c) * (v - a) at hnonneg
  nlinarith

end SFLean.Full.W.THW060

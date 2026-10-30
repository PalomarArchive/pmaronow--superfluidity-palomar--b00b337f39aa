module

public import SFLean.Full.Magnetic.GeneratorNodes
public import OAI.Analysis.HardSphere.PathBounds.PathTailConstant

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX046

open SFLean.Full.Defs SFLean.Full.Magnetic

theorem coordinateWiener_eq (N : ℕ) :
    coordinateWiener N = OAI.HardSphere.coordinateWiener N := rfl

theorem trajectory_dist_le (p : Problem) (t : ℝ)
    {w : Paths.Direction p.N → C(Paths.Time, ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ d, ‖w d‖ ≤ B) (X : State p) (s : Paths.Time) :
    dist (trajectory p t w X s) X ≤ Real.sqrt (2*t)*B := by
  have hC : 0 ≤ Real.sqrt (2*t)*B := mul_nonneg (Real.sqrt_nonneg _) hB
  apply (dist_pi_le_iff hC).mpr
  intro i
  apply (dist_pi_le_iff hC).mpr
  intro c
  change dist (X i c + ((Real.sqrt (2*t)*w (i,c) s : ℝ) : AddCircle p.M.val))
    (X i c) ≤ _
  rw [dist_eq_norm, add_sub_cancel_left]
  calc
    _ ≤ ‖Real.sqrt (2*t)*w (i,c) s‖ := QuotientAddGroup.norm_mk_le_norm
    _ = Real.sqrt (2*t)*‖w (i,c) s‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt (2*t)*B := mul_le_mul_of_nonneg_left
      (((w (i,c)).norm_coe_le_norm s).trans (hw (i,c))) (Real.sqrt_nonneg _)

theorem survival_of_small_path (p : Problem) (t : ℝ) {K : Set (State p)}
    {δ B : ℝ} (hB : 0 ≤ B) (hK : Metric.cthickening δ K ⊆ p.domain)
    (ht : Real.sqrt (2*t)*B ≤ δ)
    {w : Paths.Direction p.N → C(Paths.Time, ℝ)} (hw : ∀ d, ‖w d‖ ≤ B)
    {X : State p} (hX : X ∈ K) : trajectory p t w X ∈ survival p := by
  intro s
  apply hK
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ hX
    ((trajectory_dist_le p t hB hw X s).trans ht)

theorem coordinate_tail8 (N : ℕ) {B : ℝ} (hB : 0 < B) :
    coordinateWiener N {w | ∃ d, B*OAI.HardSphere.Wiener.normMultiplier < ‖w d‖} ≤
      ENNReal.ofReal (OAI.HardSphere.pathTailConstant N * B⁻¹^8) := by
  rw [coordinateWiener_eq]
  calc
    _ = ENNReal.ofReal ((OAI.HardSphere.coordinateWiener N).real
        {w | ∃ d, B*OAI.HardSphere.Wiener.normMultiplier < ‖w d‖}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (OAI.HardSphere.coordinateWiener_tail8_real N hB)

theorem N12ExitTailStatement_holds : SFLean.Full.Magnetic.N12ExitTailStatement := by
  intro p hp f hf
  obtain ⟨δ, hδpos, hδ⟩ := hf.2.1.exists_cthickening_subset_open hp.1.2.1 hf.2.2
  let C0 : ℝ := OAI.HardSphere.pathTailConstant p.N *
    (OAI.HardSphere.Wiener.normMultiplier / δ)^8 * 16
  have hC0 : 0 ≤ C0 := by
    have h := OAI.HardSphere.pathTailConstant_nonneg p.N
    dsimp [C0]
    positivity
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro t ht _ X hX
  let B : ℝ := δ / (Real.sqrt (2*t) * OAI.HardSphere.Wiener.normMultiplier)
  have hs : 0 < Real.sqrt (2*t) := Real.sqrt_pos.2 (by positivity)
  have hM := OAI.HardSphere.Wiener.normMultiplier_pos
  have hB : 0 < B := div_pos hδpos (mul_pos hs hM)
  have hBt : Real.sqrt (2*t)*(B*OAI.HardSphere.Wiener.normMultiplier) ≤ δ := by
    dsimp [B]
    field_simp
    exact le_rfl
  have hsub : {w | trajectory p t w X ∉ survival p} ⊆
      {w | ∃ d, B*OAI.HardSphere.Wiener.normMultiplier < ‖w d‖} := by
    intro w hw
    by_contra hn
    apply hw
    apply survival_of_small_path p t (mul_nonneg hB.le hM.le) hδ hBt ?_ hX
    intro d
    exact le_of_not_gt fun hd => hn ⟨d, hd⟩
  calc
    _ ≤ coordinateWiener p.N
        {w | ∃ d, B*OAI.HardSphere.Wiener.normMultiplier < ‖w d‖} := measure_mono hsub
    _ ≤ ENNReal.ofReal (OAI.HardSphere.pathTailConstant p.N * B⁻¹^8) :=
      coordinate_tail8 p.N hB
    _ = ENNReal.ofReal (C0*t^4) := by
      congr 1
      dsimp [B, C0]
      rw [inv_div]
      calc
        _ = OAI.HardSphere.pathTailConstant p.N *
            (OAI.HardSphere.Wiener.normMultiplier/δ)^8 * (Real.sqrt (2*t)^2)^4 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2*t)]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg ht.le 4])

end SFLean.Full.W.MGX046

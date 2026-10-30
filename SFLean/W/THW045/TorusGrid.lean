module

public import SFLean.W.THW045.Periodic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

def gridBase : Point := fun _ => -(1 / 2)

def finiteSite {K : ℕ} (v : OAI.HardSphere.CubeCell K) : Site :=
  ![(v.1.val : ℤ), (v.2.1.val : ℤ), (v.2.2.val : ℤ)]

theorem pointTuple_cellBase_finiteSite {K : ℕ} (v : OAI.HardSphere.CubeCell K) :
    pointTuple (cellBase (finiteSite v)) =
      OAI.HardSphere.SphericalCoordinates.subcubeBase (pointTuple gridBase) 1 v := by
  simp [pointTuple, cellBase, finiteSite, gridBase,
    OAI.HardSphere.SphericalCoordinates.subcubeBase]
  constructor <;> [ring; constructor <;> ring]

theorem finiteSite_bounds {K : ℕ} (v : OAI.HardSphere.CubeCell K) (c : Fin 3) :
    0 ≤ finiteSite v c ∧ finiteSite v c < (K : ℤ) := by
  fin_cases c
  · change 0 ≤ (v.1.val : ℤ) ∧ (v.1.val : ℤ) < (K : ℤ)
    exact ⟨by positivity, Int.ofNat_lt.mpr v.1.isLt⟩
  · change 0 ≤ (v.2.1.val : ℤ) ∧ (v.2.1.val : ℤ) < (K : ℤ)
    exact ⟨by positivity, Int.ofNat_lt.mpr v.2.1.isLt⟩
  · change 0 ≤ (v.2.2.val : ℤ) ∧ (v.2.2.val : ℤ) < (K : ℤ)
    exact ⟨by positivity, Int.ofNat_lt.mpr v.2.2.isLt⟩

theorem lintegral_cube_grid (j K : ℕ) (F : Config j → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F X ∂cubeLaw j gridBase (K : ℝ)) =
      ∑ σ : Fin j → OAI.HardSphere.CubeCell K,
        ∫⁻ X, F X ∂sectorLaw (cellBase ∘ finiteSite ∘ σ) 1 := by
  have hp := configurationFin_preserving_native (fun _ : Fin j => gridBase) (K : ℝ)
  have hn : (∫⁻ X, F (OAI.HardSphere.SphericalCoordinates.configurationFin j X)
      ∂Measure.pi (fun _ : Fin j => (volume : Measure DonorPoint).restrict
        (OAI.HardSphere.SphericalCoordinates.cube (pointTuple gridBase) (K : ℝ)))) =
      ∫⁻ X, F X ∂cubeLaw j gridBase (K : ℝ) := hp.lintegral_comp hF
  rw [← hn]
  have hsub := OAI.HardSphere.SphericalCoordinates.cube_configuration_subdivision
    (n := j) (j := K) (pointTuple gridBase) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [mul_one] at hsub
  rw [hsub, Measure.sum_fintype, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hq := (configurationFin_preserving_native (cellBase ∘ finiteSite ∘ σ) 1).lintegral_comp hF
  simpa only [Function.comp_apply, pointTuple_cellBase_finiteSite] using hq

theorem torus_pairCount_eq_on_finite_sector {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) {j : ℕ} (I : Finset (Fin j))
    (σ : Fin j → OAI.HardSphere.CubeCell K) {X : Config j}
    (hX : X ∈ gridSector (finiteSite ∘ σ)) :
    pairCount (.torus L) I X = pairCount (.container univ) I X := by
  have he (i : Fin j) : cellIndex (.torus L) (X i) = cellIndex (.container univ) (X i) := by
    ext c
    change ⌊X i c + 1 / 2⌋ % ⌊L.val⌋ = ⌊X i c + 1 / 2⌋
    have hi : ⌊X i c + 1 / 2⌋ = finiteSite (σ i) c := congrFun (hX i) c
    rw [hi, hL, Int.floor_natCast]
    exact Int.emod_eq_of_lt (finiteSite_bounds (σ i) c).1 (finiteSite_bounds (σ i) c).2
  unfold pairCount cellCount
  simp only [he]

theorem smooth_torus_cube_cell_lintegral {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (I : Finset (Fin j)) {r : ℝ} (hr : 0 < r)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount (.torus L) I X) *
      ENNReal.ofReal (‖f X‖ ^ 2) ∂cubeLaw j gridBase L.val) ≤
      ∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂cubeLaw j gridBase L.val := by
  have hm (i : Fin j) : Measurable (fun X => ENNReal.ofReal
      (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)) := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_sum
    intro q hq
    exact ((continuous_derivative hf (i, q)).norm.pow 2).measurable
  have hleft : Measurable (fun X =>
      ENNReal.ofReal (cubeConstant * r * pairCount (.torus L) I X) *
        ENNReal.ofReal (‖f X‖ ^ 2)) :=
    (((measurable_const.mul (measurable_pairCount (.torus L) I)).ennreal_ofReal).mul
      ((hf.continuous.norm.pow 2).measurable.ennreal_ofReal))
  rw [hL, lintegral_cube_grid j K _ hleft,
    lintegral_cube_grid j K (fun X => ∑ i ∈ I, ENNReal.ofReal
      (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2))
        (Finset.measurable_sum I (fun i hi => hm i))]
  apply Finset.sum_le_sum
  intro σ hσ
  calc
    _ = ∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount (.container univ) I X) *
        ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (cellBase ∘ finiteSite ∘ σ) 1 := by
      apply lintegral_congr_ae
      filter_upwards [ae_gridSector (finiteSite ∘ σ)] with X hX
      rw [torus_pairCount_eq_on_finite_sector L hL I σ hX]
    _ ≤ _ := (smooth_gridSector_cell_energy hf I hr (finiteSite ∘ σ) hz).trans_eq
      (lintegral_finsetSum I (fun i hi => hm i)).symm

end SFLean.Full.W.THW045

module

public import SFLean.W.THW045.Grid
public import SFLean.W.THW045.Normalization

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

theorem smooth_container_cell_lintegral {U : Set Point} {j : ℕ}
    {f : Config j → ℂ} (hf : ContDiff ℝ 1 f) (I : Finset (Fin j)) {r : ℝ}
    (hr : 0 < r)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount (.container U) I X) *
      ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw (.container U) j) ≤
      ∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw (.container U) j := by
  have hm (i : Fin j) : Measurable (fun X => ENNReal.ofReal
      (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)) := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_sum
    intro q hq
    exact ((continuous_derivative hf (i, q)).norm.pow 2).measurable
  rw [← sum_grid_sectorLaw U j, lintegral_sum_measure, lintegral_sum_measure]
  apply ENNReal.tsum_le_tsum
  intro σ
  exact (smooth_gridSector_cell_energy hf I hr σ hz).trans_eq
    (lintegral_finsetSum I (fun i hi => hm i)).symm

theorem smoothCore_container_cell_energy {U : Set Point} {r : ℝ} {j : ℕ}
    (I : Finset (Fin j)) (hr : 0 < r) (u : Jet (.container U) j)
    (hu : u ∈ smoothCore (.container U) r j univ false) :
    cubeConstant * r * vectorExpect u (pairCount (.container U) I) ≤ selectedKinetic I u := by
  classical
  rcases hu with ⟨f, hsmooth, hper, hcompact, hsupp, hbos, hf, hd, rfl⟩
  have h1 : ContDiff ℝ 1 f := hsmooth.of_le (by simp)
  have hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0 := by
    intro X i k hik hdist
    by_contra hX
    have hallowed := hsupp (subset_tsupport f hX)
    exact (not_lt_of_ge hdist) (hallowed.2 i k hik)
  exact cellEnergy_of_lintegral h1 I hr hf hd
    (smooth_container_cell_lintegral h1 I hr hz)

theorem container_cell_energy (U : Set Point) {r : ℝ} {j : ℕ}
    (I : Finset (Fin j)) (hr : 0 < r) (u : Jet (.container U) j)
    (hu : u ∈ formDomain (.container U) r j univ false) :
    Integrable (fun X => pairCount (.container U) I X * ‖u.1 X‖ ^ 2)
        (configLaw (.container U) j) ∧
      cubeConstant * r * vectorExpect u (pairCount (.container U) I) ≤ selectedKinetic I u :=
  cellEnergy_of_smooth I (fun v hv => smoothCore_container_cell_energy I hr v hv) u hu

end SFLean.Full.W.THW045

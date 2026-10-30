module

public import SFLean.W.THW045.TorusGrid
public import SFLean.W.THW045.Normalization

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

theorem torus_distance_le_euclidean (L : OAI.HardSphere.Length) (x y : Point) :
    distance (.torus L) x y ≤ distance (.container univ) x y := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c hc
  exact OAI.HardSphere.addCircle_dist_coe_sq_le L (x c) (y c)

theorem smooth_torus_cell_lintegral {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (hper : periodic (.torus L) j f)
    (I : Finset (Fin j)) {r : ℝ} (hr : 0 < r)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount (.torus L) I X) *
      ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw (.torus L) j) ≤
      ∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw (.torus L) j := by
  have hm (i : Fin j) : Measurable (fun X => ENNReal.ofReal
      (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)) := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_sum
    intro q hq
    exact ((continuous_derivative hf (i, q)).norm.pow 2).measurable
  have hleftMeas : Measurable (fun X =>
      ENNReal.ofReal (cubeConstant * r * pairCount (.torus L) I X) *
        ENNReal.ofReal (‖f X‖ ^ 2)) :=
    (((measurable_const.mul (measurable_pairCount (.torus L) I)).ennreal_ofReal).mul
      ((hf.continuous.norm.pow 2).measurable.ennreal_ofReal))
  have hleft := lintegral_periodic_cube j L gridBase _ hleftMeas (by
    intro z X
    rw [periodic_pairCount L hL, hper z X])
  have hright := lintegral_periodic_cube j L gridBase
    (fun X => ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2))
      (Finset.measurable_sum I (fun i hi => hm i)) (by
        intro z X
        simp only [periodic_derivative L hper])
  have h := smooth_torus_cube_cell_lintegral L hL hf I hr hz
  rw [hleft, hright] at h
  exact h

theorem smoothCore_torus_cell_energy {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) {r : ℝ} {j : ℕ} (I : Finset (Fin j)) (hr : 0 < r)
    (u : Jet (.torus L) j) (hu : u ∈ smoothCore (.torus L) r j univ false) :
    cubeConstant * r * vectorExpect u (pairCount (.torus L) I) ≤ selectedKinetic I u := by
  rcases hu with ⟨f, hsmooth, hper, hcompact, hsupp, hbos, hf, hd, rfl⟩
  have h1 : ContDiff ℝ 1 f := hsmooth.of_le (by simp)
  have hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0 := by
    intro X i k hik hdist
    by_contra hX
    have hallowed := hsupp (subset_tsupport f hX)
    exact (not_lt_of_ge ((torus_distance_le_euclidean L (X i) (X k)).trans hdist))
      (hallowed.2 i k hik)
  exact cellEnergy_of_lintegral h1 I hr hf hd
    (smooth_torus_cell_lintegral L hL h1 hper I hr hz)

theorem torus_cell_energy {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) {r : ℝ} {j : ℕ} (I : Finset (Fin j)) (hr : 0 < r)
    (u : Jet (.torus L) j) (hu : u ∈ formDomain (.torus L) r j univ false) :
    Integrable (fun X => pairCount (.torus L) I X * ‖u.1 X‖ ^ 2) (configLaw (.torus L) j) ∧
      cubeConstant * r * vectorExpect u (pairCount (.torus L) I) ≤ selectedKinetic I u :=
  cellEnergy_of_smooth I (fun v hv => smoothCore_torus_cell_energy L hL I hr v hv) u hu

end SFLean.Full.W.THW045

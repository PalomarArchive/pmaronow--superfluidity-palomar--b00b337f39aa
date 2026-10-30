module

public import SFLean.W.THX010.Smooth

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.THX010

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW048

theorem sparseCube_quarter_bound (c : Point) {l : ℝ} (hl : 0 < l)
    (E : Set (Config 1)) (hE : MeasurableSet E)
    (hhalf : cubeLaw 1 c l univ / 2 ≤ cubeLaw 1 c l E)
    (u : CubeJet 1 c l) (hu : u ∈ cubeH1 1 c l)
    (hzero : ∀ᵐ X ∂(cubeLaw 1 c l).restrict E, u.1 X = 0) :
    ‖u.1‖ ^ 2 ≤ l ^ 2 / 4 * ∑ p : Direction 1, ‖u.2 p‖ ^ 2 := by
  let := cube_law_finite c l
  have hs := sparse_projection_factor_two (cubeLaw 1 c l) E hE hhalf u.1 hzero
  have hc := cube_centered_bound_of_smooth c l (l ^ 2 / 8) (cubeProjection c l)
    (fun f hf hm hd => smooth_cube_projection_bound c hl f hf hm hd) u hu
  change ‖u.1‖ ^ 2 ≤ 2 * ‖u.1 - cubeProjection c l u.1‖ ^ 2 at hs
  calc
    ‖u.1‖ ^ 2 ≤ 2 * ‖u.1 - cubeProjection c l u.1‖ ^ 2 := hs
    _ ≤ 2 * (l ^ 2 / 8 * ∑ p : Direction 1, ‖u.2 p‖ ^ 2) := by linarith
    _ = _ := by ring

theorem SparseCubePoincareStatement_holds : SparseCubePoincareStatement := by
  intro c l hl E hE hhalf u hu hzero
  have hs := sparseCube_quarter_bound c hl E hE hhalf u hu hzero
  have hpi : Real.pi ^ 2 ≤ 12 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hc : l ^ 2 / 4 ≤ 3 * l ^ 2 / Real.pi ^ 2 := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4)
      (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpi (sq_nonneg l)]
  exact hs.trans (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end SFLean.Full.W.THX010

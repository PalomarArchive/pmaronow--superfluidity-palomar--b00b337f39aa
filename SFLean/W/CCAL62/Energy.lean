module

public import SFLean.W.CCAL62.Grid

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL62

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL

theorem gridEnergy_of_lintegral {U : Set Point} {r l : ℝ} {j : ℕ}
    {f : Config j → ℂ} (h1 : ContDiff ℝ 1 f) (I : Finset (Fin j))
    (hr : 0 < r) (hl : 0 < l) (hf : MemLp f 2 (configLaw (.container U) j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw (.container U) j))
    (hlower : (∫⁻ X, ENNReal.ofReal (cubeConstant * r / l ^ 3 * gridPairs l I X) *
        ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw (.container U) j) ≤
      ∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw (.container U) j) :
    cubeConstant * r / l ^ 3 * vectorExpect
      (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) (gridPairs l I) ≤
      selectedKinetic I (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) := by
  have he : (fun X => gridPairs l I X * ‖hf.toLp f X‖ ^ 2) =ᵐ[
      configLaw (.container U) j] fun X => gridPairs l I X * ‖f X‖ ^ 2 := by
    filter_upwards [hf.coeFn_toLp] with X hX
    rw [hX]
  have hv : vectorExpect (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
      (gridPairs l I) = ∫ X, gridPairs l I X * ‖f X‖ ^ 2 ∂configLaw (.container U) j :=
    integral_congr_ae he
  have hi := (integrable_gridPairs l I
    (hf.toLp f, fun p => (hd p).toLp (derivative j f p))).congr he
  have hc : 0 ≤ cubeConstant * r / l ^ 3 := by unfold cubeConstant; positivity
  have hleft : ENNReal.ofReal (cubeConstant * r / l ^ 3 *
      vectorExpect (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
        (gridPairs l I)) =
      ∫⁻ X, ENNReal.ofReal (cubeConstant * r / l ^ 3 * gridPairs l I X) *
        ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw (.container U) j := by
    rw [hv, ← integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul (cubeConstant * r / l ^ 3))
      (Filter.Eventually.of_forall fun X =>
        mul_nonneg hc (mul_nonneg (gridPairs_nonneg l I X) (sq_nonneg _)))]
    apply lintegral_congr
    intro X
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (gridPairs_nonneg l I X))]
    congr 1
    ring
  have hgrad (i : Fin j) :
      (∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw (.container U) j) =
      ∑ q : Fin 3, ENNReal.ofReal (‖(hd (i, q)).toLp (derivative j f (i, q))‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_finsetSum (f := fun q X => ENNReal.ofReal (‖derivative j f (i, q) X‖ ^ 2))
      Finset.univ (fun q hq =>
        ((THW045.continuous_derivative h1 (i, q)).norm.pow 2).measurable.ennreal_ofReal)]
    apply Finset.sum_congr rfl
    intro q hq
    exact (OAI.HardSphere.smooth_norm_lintegral (hd (i, q))).symm
  have hright :
      (∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw (.container U) j) =
      ENNReal.ofReal (selectedKinetic I
        (hf.toLp f, fun p => (hd p).toLp (derivative j f p))) := by
    rw [lintegral_finsetSum I]
    · simp_rw [hgrad]
      unfold selectedKinetic
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      apply Finset.sum_congr rfl
      intro i hi
      exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
    · intro i hi
      apply Measurable.ennreal_ofReal
      apply Finset.measurable_sum
      intro q hq
      exact ((THW045.continuous_derivative h1 (i, q)).norm.pow 2).measurable
  apply (ENNReal.ofReal_le_ofReal_iff (by unfold selectedKinetic; positivity)).mp
  rw [hleft, ← hright]
  exact hlower

theorem smoothCore_grid_energy {U : Set Point} {r l : ℝ} {j : ℕ}
    (I : Finset (Fin j)) (hr : 0 < r) (hl : 0 < l) (u : Jet (.container U) j)
    (hu : u ∈ smoothCore (.container U) r j univ false) :
    cubeConstant * r / l ^ 3 * vectorExpect u (gridPairs l I) ≤ selectedKinetic I u := by
  classical
  rcases hu with ⟨f, hsmooth, hper, hcompact, hsupp, hbos, hf, hd, rfl⟩
  have h1 : ContDiff ℝ 1 f := hsmooth.of_le (by simp)
  have hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0 := by
    intro X i k hik hdist
    by_contra hX
    have hallowed := hsupp (subset_tsupport f hX)
    exact (not_lt_of_ge hdist) (hallowed.2 i k hik)
  exact gridEnergy_of_lintegral h1 I hr hl hf hd
    (smooth_grid_energy_lintegral h1 I hr hl hz)

theorem container_grid_energy (U : Set Point) {r l : ℝ} {j : ℕ}
    (I : Finset (Fin j)) (hr : 0 < r) (hl : 0 < l) (u : Jet (.container U) j)
    (hu : u ∈ formDomain (.container U) r j univ false) :
    Integrable (fun X => gridPairs l I X * ‖u.1 X‖ ^ 2)
        (configLaw (.container U) j) ∧
      cubeConstant * r / l ^ 3 * vectorExpect u (gridPairs l I) ≤ selectedKinetic I u := by
  refine ⟨integrable_gridPairs l I u, ?_⟩
  have hc : IsClosed {v : Jet (.container U) j |
      cubeConstant * r / l ^ 3 * vectorExpect v (gridPairs l I) ≤ selectedKinetic I v} :=
    isClosed_le (continuous_const.mul (continuous_vectorExpect_gridPairs U l I))
      (THW045.continuous_selectedKinetic (.container U) I)
  exact hc.closure_subset_iff.mpr (fun v hv => smoothCore_grid_energy I hr hl v hv) hu

theorem GridCellEnergyStatement_holds : SFLean.Full.Contrib.CCAL.GridCellEnergyStatement := by
  intro U hU r l hr hl j I u hu
  exact container_grid_energy U I hr hl u hu

end SFLean.Full.W.CCAL62

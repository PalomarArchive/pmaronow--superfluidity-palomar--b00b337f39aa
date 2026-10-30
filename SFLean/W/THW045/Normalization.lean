module

public import SFLean.W.THW045.Sector
public import SFLean.W.THW045.Closure

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

theorem cellEnergy_of_lintegral {g : Geometry} {r : ℝ} {j : ℕ}
    {f : Config j → ℂ} (h1 : ContDiff ℝ 1 f) (I : Finset (Fin j)) (hr : 0 < r)
    (hf : MemLp f 2 (configLaw g j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j))
    (hlower : (∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount g I X) *
        ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw g j) ≤
      ∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw g j) :
    cubeConstant * r * vectorExpect
      (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) (pairCount g I) ≤
      selectedKinetic I (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) := by
  have he : (fun X => pairCount g I X * ‖hf.toLp f X‖ ^ 2) =ᵐ[
      configLaw g j] fun X => pairCount g I X * ‖f X‖ ^ 2 := by
    filter_upwards [hf.coeFn_toLp] with X hX
    rw [hX]
  have hv : vectorExpect (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
      (pairCount g I) =
      ∫ X, pairCount g I X * ‖f X‖ ^ 2 ∂configLaw g j :=
    integral_congr_ae he
  have hi := (integrable_pairCount g I
    (hf.toLp f, fun p => (hd p).toLp (derivative j f p))).congr he
  have hc : 0 ≤ cubeConstant * r := by unfold cubeConstant; positivity
  have hleft : ENNReal.ofReal (cubeConstant * r *
      vectorExpect (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
        (pairCount g I)) =
      ∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount g I X) *
        ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw g j := by
    rw [hv, ← integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul (cubeConstant * r))
      (Filter.Eventually.of_forall fun X =>
        mul_nonneg hc (mul_nonneg (pairCount_nonneg g I X) (sq_nonneg _)))]
    apply lintegral_congr
    intro X
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (pairCount_nonneg g I X))]
    congr 1
    ring
  have hgrad (i : Fin j) :
      (∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw g j) =
      ∑ q : Fin 3, ENNReal.ofReal (‖(hd (i, q)).toLp (derivative j f (i, q))‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_finsetSum (f := fun q X => ENNReal.ofReal (‖derivative j f (i, q) X‖ ^ 2))
      Finset.univ (fun q hq =>
      ((continuous_derivative h1 (i, q)).norm.pow 2).measurable.ennreal_ofReal)]
    apply Finset.sum_congr rfl
    intro q hq
    exact (OAI.HardSphere.smooth_norm_lintegral (hd (i, q))).symm
  have hright :
      (∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw g j) =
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
      exact ((continuous_derivative h1 (i, q)).norm.pow 2).measurable
  apply (ENNReal.ofReal_le_ofReal_iff (by unfold selectedKinetic; positivity)).mp
  rw [hleft, ← hright]
  exact hlower

end SFLean.Full.W.THW045

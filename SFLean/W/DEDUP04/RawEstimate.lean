module

public import SFLean.W.DEDUP04.RawPointwise

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP04

theorem nearCount_integrable {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (X : Config j) :
    Integrable (nearCount g r w X) (pointLaw g) :=
  integrable_finsetSum _ (fun i _ => closeBox_indicator_integrable g hr (X i))

theorem nearCount_integral {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (X : Config j) :
    (∫ y, nearCount g r w X y ∂pointLaw g) ≤
      (localOccupancy g r w X : ℝ) * (4*r)^3 := by
  unfold nearCount
  rw [integral_finsetSum _ (fun i _ => closeBox_indicator_integrable g hr (X i))]
  calc
    _ = ∑ i ∈ relevantLabels g r w X, (pointLaw g).real (closeBox g r (X i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator_one (closeBox_measurable g r (X i))
    _ ≤ ∑ i ∈ relevantLabels g r w X, (4*r)^3 :=
      Finset.sum_le_sum (fun i _ => (closeBox_measure g hr (X i)).2)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; rfl

theorem raw_fiber_estimate {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j)
    (hd : ∀ᵐ y ∂pointLaw g,
      DifferentiableAt ℝ (jointCutoff g r j) (Fin.cons y X)) :
    (∀ p : Direction (j+1), Integrable (fun y =>
      rawCoordinate g r w j p (Fin.cons y X)^2) (pointLaw g)) ∧
    (∑ p : Direction (j+1), ∫ y, rawCoordinate g r w j p (Fin.cons y X)^2 ∂pointLaw g) ≤
      20000*(w.cost+w.bound*localOccupancy g r w X*r) := by
  let M : Point → ℝ := fun y =>
    2*orbitalGradient w y + (288/r^2)*w.bound*nearCount g r w X y
  have hM : Integrable M (pointLaw g) :=
    (hw.2.2.2.2.2.2.1.const_mul 2).add
      ((nearCount_integrable g hr w X).const_mul ((288/r^2)*w.bound))
  have hbound : ∀ᵐ y ∂pointLaw g,
      (∑ p : Direction (j+1), rawCoordinate g r w j p (Fin.cons y X)^2) ≤ M y :=
    hd.mono (fun y hy => raw_gradient_pointwise g hr w hw X y hy)
  have hi (p : Direction (j+1)) :
      Integrable (fun y => rawCoordinate g r w j p (Fin.cons y X)^2) (pointLaw g) := by
    have hmeas : Measurable (fun y => rawCoordinate g r w j p (Fin.cons y X)^2) :=
      ((measurable_fderiv_apply_const ℝ (rawInsertion g r w j)
        (Pi.single p.1 (Pi.single p.2 1))).comp
          (show Measurable (fun y : Point => Fin.cons y X) from by fun_prop)).pow_const 2
    apply hM.mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun p _ => sq_nonneg
      (rawCoordinate g r w j p (Fin.cons y X))) (Finset.mem_univ p)).trans hy
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum _ (fun p _ => hi p)]
  calc
    _ ≤ ∫ y, M y ∂pointLaw g :=
      integral_mono_ae (integrable_finsetSum _ (fun p _ => hi p)) hM hbound
    _ = 2*(∫ y, orbitalGradient w y ∂pointLaw g) +
        ((288/r^2)*w.bound)*(∫ y, nearCount g r w X y ∂pointLaw g) := by
      rw [integral_add (hw.2.2.2.2.2.2.1.const_mul 2)
        ((nearCount_integrable g hr w X).const_mul ((288/r^2)*w.bound))]
      rw [integral_const_mul, integral_const_mul]
    _ ≤ 2*w.cost + ((288/r^2)*w.bound)*((localOccupancy g r w X : ℝ)*(4*r)^3) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hw.2.2.2.2.2.2.2 (by norm_num)
      · exact mul_le_mul_of_nonneg_left (nearCount_integral g hr w X)
          (by positivity [hw.2.2.2.2.1])
    _ = 2*w.cost + 18432*w.bound*localOccupancy g r w X*r := by
      field_simp [ne_of_gt hr]; ring
    _ ≤ _ := by
      have hc : 0 ≤ w.cost := (integral_nonneg (fun y =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hw.2.2.2.2.2.2.2
      have hb : 0 ≤ w.bound*localOccupancy g r w X*r := by positivity [hw.2.2.2.2.1]
      nlinarith

theorem RawCutoffEnergyStatement_holds : RawCutoffEnergyStatement := by
  refine ⟨20000, by norm_num, ?_⟩
  intro g _hg r w hr hw j
  filter_upwards [jointCutoff_ae_fiber_differentiable g hr j] with X hX
  refine ⟨hX.mono (fun y hy => rawInsertion_differentiable g r w hw (Fin.cons y X) hy), ?_⟩
  exact raw_fiber_estimate g hr w hw X hX

end SFLean.Full.W.DEDUP04

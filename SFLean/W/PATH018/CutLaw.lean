module

public import SFLean.W.PATH018.Density

@[expose] public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.PATH018

open SFLean.Full.Defs.Paths

def packStart (N : ℕ) (z : Direction N → ℝ) : Start N :=
  fun i => WithLp.toLp 2 (fun c => z (i,c))

theorem continuous_packStart (N : ℕ) : Continuous (packStart N) := by
  unfold packStart
  fun_prop

theorem packedGaussian_heat (N : ℕ) (δ : Duration) (M : Start N) :
    (Measure.pi (fun d : Direction N => gaussianReal (M d.1 d.2)
      (Real.toNNReal (2 * δ.val)))).map (packStart N) =
    (configurationLebesgue N).withDensity (endpointWeight N δ M) := by
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  let ν (i : Fin N) := (Measure.pi (fun c : Fin 3 =>
    gaussianReal (M i c) (Real.toNNReal (2 * δ.val)))).map (WithLp.toLp 2)
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i => by unfold ν; infer_instance
  have hν (i : Fin N) : ν i = euclideanLebesgue.withDensity
      (fun y => ENNReal.ofReal (heatDensity δ (y - M i))) := euclidean_gaussian_heat δ (M i)
  have hc := Measure.infinitePi_map_curry (fun (i : Fin N) (c : Fin 3) =>
    gaussianReal (M i c) (Real.toNNReal (2 * δ.val)))
  simp only [Measure.infinitePi_eq_pi] at hc
  have hp :
      (Measure.pi (fun d : Direction N => gaussianReal (M d.1 d.2)
        (Real.toNNReal (2 * δ.val)))).map (packStart N) = Measure.pi ν := by
    have hm : Measurable (fun z : Fin N → Fin 3 → ℝ =>
        fun i => WithLp.toLp 2 (z i)) := by fun_prop
    rw [show packStart N = (fun z : Fin N → Fin 3 → ℝ =>
      fun i => WithLp.toLp 2 (z i)) ∘ MeasurableEquiv.curry (Fin N) (Fin 3) ℝ from rfl,
      ← Measure.map_map hm (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).measurable,
      hc, Measure.pi_map_pi (fun _ => (by fun_prop :
        Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → R3)).aemeasurable)]
  rw [hp]
  have h := pi_density_real (fun _ : Fin N => euclideanLebesgue) ν
    (fun i y => heatDensity δ (y - M i)) (fun i => integrable_heat δ (M i))
    (fun i y => heatDensity_nonneg δ (y - M i)) hν
  refine h.trans ?_
  congr 1
  funext Y
  exact ENNReal.ofReal_prod_of_nonneg (fun i hi => heatDensity_nonneg δ (Y i - M i))

def cutLaw (N : ℕ) (β γ : Duration) (X Z : Start N) : Measure (Start N) :=
  (cutGaussian N (cutTime β γ)).map (cutPosition N β γ X Z)

theorem cutLaw_probability (N : ℕ) (β γ : Duration) (X Z : Start N) :
    IsProbabilityMeasure (cutLaw N β γ X Z) := by
  let : IsProbabilityMeasure (cutGaussian N (cutTime β γ)) :=
    cutGaussian_probability N (cutTime β γ)
  unfold cutLaw
  infer_instance

theorem cutLaw_heat (N : ℕ) (β γ : Duration) (X Z : Start N) :
    cutLaw N β γ X Z = (configurationLebesgue N).withDensity
      (endpointWeight N (cutDuration β γ) (cutMean N β γ X Z)) := by
  let u := cutTime β γ
  let a := Real.sqrt (2 * (β.val + γ.val))
  let M := cutMean N β γ X Z
  let v := Real.toNNReal (u.val - u.val ^ 2)
  let F (z : Direction N → ℝ) (d : Direction N) := M d.1 d.2 + a * z d
  have hv : 0 ≤ u.val - u.val ^ 2 := by
    nlinarith [u.property.1, u.property.2]
  have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * v =
      Real.toNNReal (2 * (cutDuration β γ).val) := by
    apply NNReal.coe_injective
    dsimp only [a, v]
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv,
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (cutDuration β γ).property.le),
      Real.sq_sqrt (mul_nonneg (by norm_num) (add_pos β.property γ.property).le)]
    dsimp only [u]
    rw [cutTime_val]
    dsimp only [cutDuration]
    field_simp [(add_pos β.property γ.property).ne']
    <;> ring
  have hscalar (d : Direction N) : (gaussianReal 0 v).map
      (fun z => M d.1 d.2 + a * z) =
      gaussianReal (M d.1 d.2) (Real.toNNReal (2 * (cutDuration β γ).val)) := by
    have h : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hh := (gaussianReal_const_add (gaussianReal_const_mul h a) (M d.1 d.2)).map_eq
    simpa only [mul_zero, add_zero, zero_add, id_eq, hvar] using hh
  have hF : (cutGaussian N u).map F =
      Measure.pi (fun d : Direction N => gaussianReal (M d.1 d.2)
        (Real.toNNReal (2 * (cutDuration β γ).val))) := by
    change (Measure.pi (fun _ : Direction N => gaussianReal 0 v)).map
      (fun z d => M d.1 d.2 + a * z d) = _
    rw [Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun z : ℝ => (_ : ℝ) + a * z)).aemeasurable)]
    simp only [hscalar]
  rw [cutLaw, show cutPosition N β γ X Z = packStart N ∘ F by
    funext z
    ext i c
    rfl,
    ← Measure.map_map (continuous_packStart N).measurable (by unfold F; fun_prop),
    hF, packedGaussian_heat]

theorem weighted_cutLaw (N : ℕ) (β γ : Duration) (X Z : Start N) :
    endpointWeight N (addDuration β γ) X Z • cutLaw N β γ X Z =
      (configurationLebesgue N).withDensity
        (fun Y => endpointWeight N β X Y * endpointWeight N γ Y Z) := by
  rw [cutLaw_heat, ← withDensity_smul]
  · congr 1
    funext Y
    exact endpoint_square N β γ X Y Z
  · unfold endpointWeight
    exact Finset.measurable_prod _ fun i hi =>
      ((continuous_heatDensity _).measurable.comp
        ((by fun_prop : Measurable (fun Y : Start N => Y i)).sub measurable_const)).ennreal_ofReal

end SFLean.Full.W.PATH018

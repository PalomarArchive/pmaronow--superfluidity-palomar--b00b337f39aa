module

public import SFLean.W.PATH018.Core
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH018

open SFLean.Full.Defs.Paths

def cutDuration (β γ : Duration) : Duration :=
  ⟨β.val * γ.val / (β.val + γ.val),
    div_pos (mul_pos β.property γ.property) (add_pos β.property γ.property)⟩

theorem continuous_heatDensity (β : Duration) : Continuous (heatDensity β) := by
  unfold heatDensity
  fun_prop

theorem heatDensity_nonneg (β : Duration) (x : R3) : 0 ≤ heatDensity β x := by
  have hβ := β.property
  unfold heatDensity
  simp only [Real.rpow_eq_pow]
  positivity

theorem heat_square (β γ : Duration) (x y z : R3) :
    heatDensity (addDuration β γ) (z - x) *
      heatDensity (cutDuration β γ) (y - (x + (cutTime β γ).val • (z - x))) =
    heatDensity β (y - x) * heatDensity γ (z - y) := by
  have hβ := β.property.ne'
  have hγ := γ.property.ne'
  have hT := (add_pos β.property γ.property).ne'
  have hpβ := β.property
  have hpγ := γ.property
  have hpδ := (cutDuration β γ).property
  have hnormal :
      Real.rpow (4 * Real.pi * (β.val + γ.val)) (-3 / 2 : ℝ) *
        Real.rpow (4 * Real.pi * (cutDuration β γ).val) (-3 / 2 : ℝ) =
      Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) *
        Real.rpow (4 * Real.pi * γ.val) (-3 / 2 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * (β.val + γ.val))
      (by positivity : 0 ≤ 4 * Real.pi * (cutDuration β γ).val),
      ← Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * β.val)
        (by positivity : 0 ≤ 4 * Real.pi * γ.val)]
    congr 1
    dsimp [cutDuration]
    field_simp
    <;> ring
  have hm : y - (x + (cutTime β γ).val • (z - x)) =
      (y - x) - (cutTime β γ).val • (z - x) := by abel
  have hz : z - y = (z - x) - (y - x) := by abel
  have hexp : -‖z - x‖ ^ 2 / (4 * (β.val + γ.val)) +
      -‖y - (x + (cutTime β γ).val • (z - x))‖ ^ 2 /
        (4 * (cutDuration β γ).val) =
      -‖y - x‖ ^ 2 / (4 * β.val) + -‖z - y‖ ^ 2 / (4 * γ.val) := by
    rw [hm, hz]
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (z - x) (y - x), cutTime_val, cutDuration]
    field_simp
    <;> ring
  unfold heatDensity
  dsimp only [addDuration]
  calc
    _ = (Real.rpow (4 * Real.pi * (β.val + γ.val)) (-3 / 2 : ℝ) *
        Real.rpow (4 * Real.pi * (cutDuration β γ).val) (-3 / 2 : ℝ)) *
        Real.exp (-‖z - x‖ ^ 2 / (4 * (β.val + γ.val)) +
          -‖y - (x + (cutTime β γ).val • (z - x))‖ ^ 2 /
            (4 * (cutDuration β γ).val)) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hnormal, hexp, Real.exp_add]; ring

theorem endpoint_square (N : ℕ) (β γ : Duration) (X Y Z : Start N) :
    endpointWeight N (addDuration β γ) X Z *
      endpointWeight N (cutDuration β γ) (cutMean N β γ X Z) Y =
    endpointWeight N β X Y * endpointWeight N γ Y Z := by
  unfold endpointWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← ENNReal.ofReal_mul (heatDensity_nonneg _ _),
    ← ENNReal.ofReal_mul (heatDensity_nonneg _ _)]
  exact congrArg ENNReal.ofReal (heat_square β γ (X i) (Y i) (Z i))

theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {e : A → B} (he : MeasurePreserving e μ ν)
    {f : B → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun a => f (e a))).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs]
  exact he.setLIntegral_comp_preimage hs hf

theorem density_heat (β : Duration) (x : R3) :
    OAI.HardSphere.GaussianPacking.density ((4 * β.val)⁻¹) (WithLp.ofLp x) =
      heatDensity β x := by
  have hβ := β.property
  have hs : Real.sqrt ((4 * β.val)⁻¹ / Real.pi) = (Real.sqrt (4 * Real.pi * β.val))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
    <;> ring
  have hr : (Real.sqrt (4 * Real.pi * β.val))⁻¹ ^ 3 =
      Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * β.val)]
    norm_num
  unfold OAI.HardSphere.GaussianPacking.density OAI.HardSphere.GaussianPacking.kernel
  rw [hs, hr]
  unfold heatDensity
  congr 1
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold OAI.HardSphere.GaussianPacking.square
  ring

theorem euclidean_gaussian_heat (β : Duration) (q : R3) :
    (Measure.pi (fun c : Fin 3 => ProbabilityTheory.gaussianReal (q c)
      (Real.toNNReal (2 * β.val)))).map (WithLp.toLp 2) =
    euclideanLebesgue.withDensity (fun y => ENNReal.ofReal (heatDensity β (y - q))) := by
  have hβ := β.property
  have hv : Real.toNNReal (2 * β.val) ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hscale : ((2 : ℝ) * (Real.toNNReal (2 * β.val) : ℝ))⁻¹ = (4 * β.val)⁻¹ := by
    rw [Real.coe_toNNReal _ (by positivity)]
    congr 1
    ring
  rw [OAI.HardSphere.GaussianPacking.gaussian_pi_eq (fun c => q c) hv, hscale]
  have hd : (fun y : Fin 3 → ℝ => ENNReal.ofReal
      (OAI.HardSphere.GaussianPacking.density ((4 * β.val)⁻¹) (y - WithLp.ofLp q))) =
      (fun y => ENNReal.ofReal (heatDensity β (WithLp.toLp 2 y - q))) := by
    funext y
    exact congrArg ENNReal.ofReal (density_heat β (WithLp.toLp 2 y - q))
  conv_lhs => arg 2; arg 2; rw [hd]
  have hp : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → R3)
      (MeasureTheory.volume : Measure (Fin 3 → ℝ)) euclideanLebesgue := by
    rw [euclideanLebesgue, (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
    exact PiLp.volume_preserving_toLp _
  exact map_density hp (f := fun y : R3 => ENNReal.ofReal (heatDensity β (y - q)))
    (((continuous_heatDensity β).comp
      (continuous_id.sub (continuous_const (y := q)))).measurable.ennreal_ofReal)

theorem integrable_heat (β : Duration) (q : R3) :
    Integrable (fun y => heatDensity β (y - q)) euclideanLebesgue := by
  have hβ := β.property
  have hp : MeasurePreserving (WithLp.ofLp : R3 → (Fin 3 → ℝ)) euclideanLebesgue
      (MeasureTheory.volume : Measure (Fin 3 → ℝ)) := by
    rw [euclideanLebesgue, (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
    exact PiLp.volume_preserving_ofLp _
  have hd := ((measurePreserving_sub_right (MeasureTheory.volume : Measure (Fin 3 → ℝ))
        (WithLp.ofLp q)).comp hp).integrable_comp_of_integrable
      (OAI.HardSphere.GaussianPacking.density_integrable
        (show 0 < (4 * β.val)⁻¹ by positivity))
  convert hd using 1
  funext y
  exact (density_heat β (y - q)).symm

theorem pi_density_real {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (μ ν : ∀ i, Measure (A i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : ∀ i, A i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hn : ∀ i x, 0 ≤ f i x)
    (hν : ∀ i, ν i = (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) :
    Measure.pi ν = (Measure.pi μ).withDensity
      (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hf).restrict
      (ae_of_all _ fun x => Finset.prod_nonneg fun i hi => hn i (x i))]
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp only [hν, withDensity_apply _ (hs _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i hi => integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i hi
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict (ae_of_all _ (hn i))

end SFLean.Full.W.PATH018

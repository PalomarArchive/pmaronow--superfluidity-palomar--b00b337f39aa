module

public import SFLean.W.UFK02S.BridgeCore
public import SFLean.W.PATH018.Density
public import SFLean.W.HFKA03.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.PATH018 (cutTime cutTime_val cutDuration)

def scalarHeat (β : Duration) (x y : ℝ) : ℝ :=
  Real.rpow (4 * Real.pi * β.val) (-1 / 2 : ℝ) *
    Real.exp (-(y - x)^2 / (4 * β.val))

theorem scalarHeat_nonneg (β : Duration) (x y : ℝ) : 0 ≤ scalarHeat β x y := by
  have ht := β.property
  unfold scalarHeat
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem scalarHeat_pdf (β : Duration) (x y : ℝ) :
    scalarHeat β x y = gaussianPDFReal x (Real.toNNReal (2 * β.val)) y := by
  have ht := β.property
  have hc : 0 ≤ 4 * Real.pi * β.val := by positivity
  have he : Real.rpow (4 * Real.pi * β.val) (-1 / 2 : ℝ) =
      (Real.sqrt (4 * Real.pi * β.val))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc]
    congr 1
    norm_num
  simp only [scalarHeat, gaussianPDFReal, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * β.val)]
  rw [he]
  congr 3 <;> ring

theorem gaussianDensity_prod (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) β x y = ∏ i, scalarHeat β (x i) (y i) := by
  simp only [gaussianDensity, scalarHeat, mul_one]

def endpointWeight (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) (x y : Euclidean ι) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianDensity ι (fun _ => 1) β x y)

theorem measurable_endpointWeight (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι => endpointWeight ι β z.1 z.2) :=
  (HFKA03.gaussianDensity_continuous (fun _ => 1) β).measurable.ennreal_ofReal

theorem scalarHeat_square (β γ : Duration) (x y z : ℝ) :
    scalarHeat (addDuration β γ) x z *
      scalarHeat (cutDuration β γ) (x + (cutTime β γ).val * (z-x)) y =
    scalarHeat β x y * scalarHeat γ y z := by
  have hβ := β.property.ne'
  have hγ := γ.property.ne'
  have hT := (add_pos β.property γ.property).ne'
  have hpβ := β.property
  have hpγ := γ.property
  have hpδ := (cutDuration β γ).property
  have hnormal :
      Real.rpow (4 * Real.pi * (β.val + γ.val)) (-1 / 2 : ℝ) *
        Real.rpow (4 * Real.pi * (cutDuration β γ).val) (-1 / 2 : ℝ) =
      Real.rpow (4 * Real.pi * β.val) (-1 / 2 : ℝ) *
        Real.rpow (4 * Real.pi * γ.val) (-1 / 2 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * (β.val + γ.val))
      (by positivity : 0 ≤ 4 * Real.pi * (cutDuration β γ).val),
      ← Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * β.val)
        (by positivity : 0 ≤ 4 * Real.pi * γ.val)]
    congr 1
    dsimp [cutDuration]
    field_simp
    <;> ring
  have hexp : -(z-x)^2 / (4 * (β.val + γ.val)) +
      -(y - (x + (cutTime β γ).val * (z-x)))^2 /
        (4 * (cutDuration β γ).val) =
      -(y-x)^2 / (4 * β.val) + -(z-y)^2 / (4 * γ.val) := by
    rw [cutTime_val]
    dsimp only [cutDuration]
    field_simp
    <;> ring
  unfold scalarHeat
  dsimp only [addDuration]
  calc
    _ = (Real.rpow (4 * Real.pi * (β.val + γ.val)) (-1 / 2 : ℝ) *
        Real.rpow (4 * Real.pi * (cutDuration β γ).val) (-1 / 2 : ℝ)) *
        Real.exp (-(z-x)^2 / (4 * (β.val + γ.val)) +
          -(y-(x + (cutTime β γ).val * (z-x)))^2 /
            (4 * (cutDuration β γ).val)) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hnormal, hexp, Real.exp_add]; ring

theorem endpoint_square (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (X Y Z : Euclidean ι) :
    endpointWeight ι (addDuration β γ) X Z *
      endpointWeight ι (cutDuration β γ) (cutMean ι β γ X Z) Y =
    endpointWeight ι β X Y * endpointWeight ι γ Y Z := by
  unfold endpointWeight
  rw [← ENNReal.ofReal_mul (HFKA03.zero_gaussian_nonneg _ _ _),
    ← ENNReal.ofReal_mul (HFKA03.zero_gaussian_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  simp only [gaussianDensity_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact scalarHeat_square β γ (X i) (Y i) (Z i)

theorem packedGaussian_heat (ι : Type) [Fintype ι] [DecidableEq ι]
    (δ : Duration) (M : Euclidean ι) :
    (Measure.pi (fun i : ι => gaussianReal (M i)
      (Real.toNNReal (2 * δ.val)))).map (WithLp.toLp 2) =
    (euclideanLaw ι).withDensity (endpointWeight ι δ M) := by
  have hv : Real.toNNReal (2 * δ.val) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (mul_pos (by norm_num) δ.property))
  have hd := PATH018.pi_density_real (fun _ : ι => (MeasureTheory.volume : Measure ℝ))
    (fun i : ι => gaussianReal (M i) (Real.toNNReal (2 * δ.val)))
    (fun i => gaussianPDFReal (M i) (Real.toNNReal (2 * δ.val)))
    (fun _ => integrable_gaussianPDFReal _ _) (fun _ => gaussianPDFReal_nonneg _ _)
    (fun i => gaussianReal_of_var_ne_zero (M i) hv)
  have hp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → Euclidean ι)
      (Measure.pi (fun _ : ι => (MeasureTheory.volume : Measure ℝ))) (euclideanLaw ι) := by
    rw [euclideanLaw, (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume]
    exact PiLp.volume_preserving_toLp ι
  rw [hd]
  have he : (fun z : ι → ℝ => ENNReal.ofReal
      (∏ i, gaussianPDFReal (M i) (Real.toNNReal (2 * δ.val)) (z i))) =
      (fun z => endpointWeight ι δ M (WithLp.toLp 2 z)) := by
    funext z
    simp only [endpointWeight, gaussianDensity_prod, scalarHeat_pdf]
  rw [he]
  exact PATH018.map_density hp (show Measurable (endpointWeight ι δ M) from
    (HFKA03.gaussianDensity_continuous (fun _ => 1) δ).measurable.of_uncurry_left.ennreal_ofReal)

def cutLaw (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (X Z : Euclidean ι) : Measure (Euclidean ι) :=
  (cutGaussian ι (cutTime β γ)).map (cutPosition ι β γ X Z)

theorem cutLaw_probability (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (X Z : Euclidean ι) : IsProbabilityMeasure (cutLaw ι β γ X Z) := by
  let : IsProbabilityMeasure (cutGaussian ι (cutTime β γ)) := cutGaussian_probability ι _
  unfold cutLaw
  infer_instance

theorem cutLaw_heat (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (X Z : Euclidean ι) :
    cutLaw ι β γ X Z = (euclideanLaw ι).withDensity
      (endpointWeight ι (cutDuration β γ) (cutMean ι β γ X Z)) := by
  let u := cutTime β γ
  let a := Real.sqrt (2 * (β.val + γ.val))
  let M := cutMean ι β γ X Z
  let v := Real.toNNReal (u.val - u.val ^ 2)
  let F (z : ι → ℝ) (i : ι) := M i + a * z i
  have hv : 0 ≤ u.val - u.val ^ 2 := by nlinarith [u.property.1, u.property.2]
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
  have hscalar (i : ι) : (gaussianReal 0 v).map (fun z => M i + a * z) =
      gaussianReal (M i) (Real.toNNReal (2 * (cutDuration β γ).val)) := by
    have h : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hh := (gaussianReal_const_add (gaussianReal_const_mul h a) (M i)).map_eq
    simpa only [mul_zero, add_zero, zero_add, id_eq, hvar] using hh
  have hF : (cutGaussian ι u).map F =
      Measure.pi (fun i : ι => gaussianReal (M i)
        (Real.toNNReal (2 * (cutDuration β γ).val))) := by
    change (Measure.pi (fun _ : ι => gaussianReal 0 v)).map
      (fun z i => M i + a * z i) = _
    rw [Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun z : ℝ => (_ : ℝ) + a * z)).aemeasurable)]
    simp only [hscalar]
  rw [cutLaw, show cutPosition ι β γ X Z = WithLp.toLp 2 ∘ F by
    funext z
    ext i
    rfl,
    ← Measure.map_map (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → Euclidean ι))
      (by unfold F; fun_prop), hF, packedGaussian_heat]

theorem weighted_cutLaw (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (X Z : Euclidean ι) :
    endpointWeight ι (addDuration β γ) X Z • cutLaw ι β γ X Z =
      (euclideanLaw ι).withDensity
        (fun Y => endpointWeight ι β X Y * endpointWeight ι γ Y Z) := by
  rw [cutLaw_heat, ← withDensity_smul]
  · congr 1
    funext Y
    exact endpoint_square ι β γ X Y Z
  · exact (show Measurable (endpointWeight ι (cutDuration β γ) (cutMean ι β γ X Z)) from
      (HFKA03.gaussianDensity_continuous (fun _ => 1) _).measurable.of_uncurry_left.ennreal_ofReal)

end SFLean.Full.W.UFK02S

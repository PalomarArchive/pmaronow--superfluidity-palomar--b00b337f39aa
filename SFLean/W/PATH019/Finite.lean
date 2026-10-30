module

public import SFLean.Full.Defs.Paths.SplitNodes
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Finite mass for both constructions in arbitrary-duration Euclidean bridge splitting.
The intermediate-position integral is bounded by one integrable heat weight times
one constant diagonal heat weight.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.PATH019
open SFLean.Full.Defs.Paths

theorem normalized_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  unfold normalizedEuclideanBridge
  infer_instance

theorem endpointWeight_ne_top (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≠ ∞ := by
  unfold endpointWeight
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem euclidean_finite (N : ℕ) (β : Duration) (X Y : Start N) :
    IsFiniteMeasure (euclideanBridge N β X Y) := by
  let := normalized_probability N β X Y
  exact Measure.smul_finite _ (endpointWeight_ne_top N β X Y)

theorem euclidean_mass (N : ℕ) (β : Duration) (X Y : Start N) :
    euclideanBridge N β X Y univ = endpointWeight N β X Y := by
  let := normalized_probability N β X Y
  simp [euclideanBridge]

theorem heatDensity_integrable (β : Duration) :
    Integrable (heatDensity β) euclideanLebesgue := by
  have hβ := β.property
  unfold heatDensity
  apply Integrable.const_mul
  rw [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h := Integrable.fintype_prod (fun _ : Fin 3 =>
    integrable_exp_neg_mul_sq (show 0 < (4 * β.val)⁻¹ by positivity))
  convert h using 1
  ext x
  simp only [Function.comp_def, EuclideanSpace.real_norm_sq_eq]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 1
  ring

theorem measurable_joint_paths (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply measurable_pi_iff.2
  intro i
  apply (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
  apply measurable_pi_iff.2
  intro c
  change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
    p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * β.val) * bridge (p.2 (i,c)) t)
  have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      bridge (p.2 (i,c)) t) :=
    (ContinuousMap.measurable_eval t).comp
      (measurable_bridge.comp ((measurable_pi_apply (i,c)).comp measurable_snd))
  fun_prop

theorem measurable_param_map {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure B) [SFinite μ] (F : A → B → C)
    (hF : Measurable (Function.uncurry F)) : Measurable (fun a => μ.map (F a)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hFa (a : A) : Measurable (F a) := hF.comp measurable_prodMk_left
  simp_rw [Measure.map_apply (hFa _) hs]
  exact measurable_measure_prodMk_left (hF hs)

def splitNoisePaths (N : ℕ) (β γ : Duration) (X Z Y : Start N)
    (ω : (Direction N → Noise) × (Direction N → Noise)) : SplitSpace N :=
  (Y, euclideanPaths N β X Y ω.1, euclideanPaths N γ Y Z ω.2)

theorem measurable_splitNoisePaths (N : ℕ) (β γ : Duration) (X Z : Start N) :
    Measurable (Function.uncurry (splitNoisePaths N β γ X Z)) := by
  exact measurable_fst.prodMk
    (((measurable_joint_paths N β).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst)).prodMk
      ((measurable_joint_paths N γ).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd.snd)))

theorem heatDensity_nonneg (β : Duration) (d : R3) : 0 ≤ heatDensity β d := by
  have hβ := β.property
  exact mul_nonneg
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ) _).le
    (Real.exp_pos _).le

theorem heatDensity_le_zero (β : Duration) (d : R3) :
    heatDensity β d ≤ heatDensity β 0 := by
  have hβ := β.property
  have hbase : 0 ≤ Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) :=
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ) _).le
  have he : Real.exp (-‖d‖ ^ 2 / (4 * β.val)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa [heatDensity] using mul_le_mul_of_nonneg_left he hbase

theorem endpointWeight_le_diagonal (N : ℕ) (β : Duration) (X Y Z : Start N) :
    endpointWeight N β X Y ≤ endpointWeight N β Z Z := by
  apply Finset.prod_le_prod
  intro i hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_self] using heatDensity_le_zero β (Y i - X i)

theorem endpoint_product_integrable (N : ℕ) (β : Duration) (X : Start N) :
    Integrable (fun Y : Start N => ∏ i, heatDensity β (Y i - X i))
      (configurationLebesgue N) := by
  let : euclideanLebesgue.IsAddRightInvariant := by unfold euclideanLebesgue; infer_instance
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  exact Integrable.fintype_prod (fun i => (heatDensity_integrable β).comp_sub_right (X i))

theorem endpointWeight_integral_ne_top (N : ℕ) (β : Duration) (X : Start N) :
    (∫⁻ Y, endpointWeight N β X Y ∂configurationLebesgue N) ≠ ∞ := by
  have he (Y : Start N) : endpointWeight N β X Y =
      ENNReal.ofReal (∏ i, heatDensity β (Y i - X i)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun i _ => heatDensity_nonneg β (Y i - X i))).symm
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (endpoint_product_integrable N β X)
    (Filter.Eventually.of_forall (fun Y => Finset.prod_nonneg
      (fun i _ => heatDensity_nonneg β (Y i - X i))))]
  exact ENNReal.ofReal_ne_top

theorem split_kernel_eq (N : ℕ) (β γ : Duration) (X Z Y : Start N) :
    ((euclideanBridge N β X Y).prod (euclideanBridge N γ Y Z)).map
        (fun p => (Y, p.1, p.2)) =
      (endpointWeight N β X Y * endpointWeight N γ Y Z) •
        ((independentNoise N).prod (independentNoise N)).map
          (splitNoisePaths N β γ X Z Y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  let := normalized_probability N γ Y Z
  have hm : Measurable (fun p : ContainerPath N × ContainerPath N => (Y, p.1, p.2)) :=
    measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  unfold euclideanBridge
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ hm.aemeasurable]
  unfold normalizedEuclideanBridge
  rw [Measure.map_prod_map _ _ (measurable_euclideanPaths N β X Y)
    (measurable_euclideanPaths N γ Y Z)]
  rw [Measure.map_map hm ((measurable_euclideanPaths N β X Y).prodMap
    (measurable_euclideanPaths N γ Y Z))]
  rfl

theorem measurable_endpointWeight (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
  unfold endpointWeight heatDensity
  fun_prop

theorem measurable_split_kernel (N : ℕ) (β γ : Duration) (X Z : Start N) :
    Measurable (fun Y : Start N =>
      ((euclideanBridge N β X Y).prod (euclideanBridge N γ Y Z)).map
        (fun p => (Y, p.1, p.2))) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  simp_rw [split_kernel_eq]
  have hm := measurable_param_map ((independentNoise N).prod (independentNoise N))
    (splitNoisePaths N β γ X Z) (measurable_splitNoisePaths N β γ X Z)
  have hw : Measurable (fun Y : Start N =>
      endpointWeight N β X Y * endpointWeight N γ Y Z) := by
    unfold endpointWeight heatDensity
    fun_prop
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hm)

theorem split_mass (N : ℕ) (β γ : Duration) (X Z : Start N) :
    splitBridgeMeasure N β γ X Z univ =
      ∫⁻ Y, endpointWeight N β X Y * endpointWeight N γ Y Z
        ∂configurationLebesgue N := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  rw [splitBridgeMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_split_kernel N β γ X Z).aemeasurable]
  apply lintegral_congr
  intro Y
  rw [split_kernel_eq]
  simp

theorem SplitBridgeFiniteStatement_holds :
    SFLean.Full.Defs.Paths.SplitBridgeFiniteStatement := by
  intro N β γ X Z
  let := euclidean_finite N (addDuration β γ) X Z
  refine ⟨inferInstance, ⟨?_⟩⟩
  rw [split_mass]
  have hbound :
      (∫⁻ Y, endpointWeight N β X Y * endpointWeight N γ Y Z
        ∂configurationLebesgue N) ≤
      (∫⁻ Y, endpointWeight N β X Y ∂configurationLebesgue N) *
        endpointWeight N γ Z Z := by
    calc
      _ ≤ ∫⁻ Y, endpointWeight N β X Y * endpointWeight N γ Z Z
          ∂configurationLebesgue N :=
        lintegral_mono (fun Y => mul_le_mul_right
          (endpointWeight_le_diagonal N γ Y Z Z) _)
      _ = _ := lintegral_mul_const' _ _ (endpointWeight_ne_top N γ Z Z)
  exact hbound.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (endpointWeight_integral_ne_top N β X)
      (endpointWeight_ne_top N γ Z Z)))

end SFLean.Full.W.PATH019

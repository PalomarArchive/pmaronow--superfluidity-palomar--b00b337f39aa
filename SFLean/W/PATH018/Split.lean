module

public import SFLean.W.PATH018.CutLaw

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH018

open SFLean.Full.Defs.Paths

theorem measurable_parameter_map {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure B) [SFinite μ]
    {F : A × B → C} (hF : Measurable F) :
    Measurable (fun a => μ.map (fun b => F (a,b))) := by
  have h := (Measure.measurable_map F hF).comp
    (Measurable.map_prodMk_left (ν := μ))
  simpa only [Function.comp_def, Measure.map_map hF measurable_prodMk_left] using h

theorem bind_parameter_map {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) [SFinite ν]
    {F : A × B → C} (hF : Measurable F) :
    μ.bind (fun a => ν.map (fun b => F (a,b))) = (μ.prod ν).map F := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_parameter_map ν hF).aemeasurable,
    Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
  apply lintegral_congr
  intro a
  exact Measure.map_apply (hF.comp measurable_prodMk_left) hs

theorem bind_map_left {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A)
    {f : A → B} {K : B → Measure C} (hf : Measurable f) (hK : Measurable K) :
    (μ.map f).bind K = μ.bind (K ∘ f) := by
  unfold Measure.bind
  rw [Measure.map_map hK hf]

theorem measurable_weighted_measure {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {w : A → ℝ≥0∞} {K : A → Measure B}
    (hw : Measurable w) (hK : Measurable K) :
    Measurable (fun a => w a • K a) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hK)

theorem bind_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {w : A → ℝ≥0∞} {K : A → Measure B}
    (hw : Measurable w) (hK : Measurable K) :
    (μ.withDensity w).bind K = μ.bind (fun a => w a • K a) := by
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable,
    Measure.bind_apply hs (measurable_weighted_measure hw hK).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul μ hw (g := fun a => K a s)
      ((Measure.measurable_coe hs).comp hK)]
  rfl

def splitAt (N : ℕ) (β γ : Duration) (X Z : Start N)
    (p : Start N × (BridgeFamily N × BridgeFamily N)) : SplitSpace N :=
  (p.1, physicalPaths N β X p.1 p.2.1, physicalPaths N γ p.1 Z p.2.2)

theorem continuous_splitAt (N : ℕ) (β γ : Duration) (X Z : Start N) :
    Continuous (splitAt N β γ X Z) := by
  unfold splitAt
  exact continuous_fst.prodMk
    (((continuous_physicalPaths N β).comp
      ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_physicalPaths N γ).comp
      ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_snd))))

def splitKernel (N : ℕ) (β γ : Duration) (X Z Y : Start N) : Measure (SplitSpace N) :=
  ((familyLaw N).prod (familyLaw N)).map (fun b => splitAt N β γ X Z (Y,b))

theorem measurable_splitKernel (N : ℕ) (β γ : Duration) (X Z : Start N) :
    Measurable (splitKernel N β γ X Z) := by
  let : IsProbabilityMeasure (familyLaw N) := family_probability N
  exact measurable_parameter_map ((familyLaw N).prod (familyLaw N))
    (continuous_splitAt N β γ X Z).measurable

theorem normalized_split_bind (N : ℕ) (β γ : Duration) (X Z : Start N) :
    (normalizedEuclideanBridge N (addDuration β γ) X Z).map (splitEuclidean N β γ) =
      (cutLaw N β γ X Z).bind (splitKernel N β γ X Z) := by
  let : IsProbabilityMeasure (familyLaw N) := family_probability N
  let : IsProbabilityMeasure (cutGaussian N (cutTime β γ)) :=
    cutGaussian_probability N (cutTime β γ)
  have hsplit := (continuous_splitAt N β γ X Z).measurable
  rw [normalized_split_law, cutLaw,
    bind_map_left _ (continuous_cutPosition N β γ X Z).measurable
      (measurable_splitKernel N β γ X Z)]
  change _ = (cutGaussian N (cutTime β γ)).bind
    (fun z => ((familyLaw N).prod (familyLaw N)).map
      (fun b => splitAt N β γ X Z (cutPosition N β γ X Z z,b)))
  have hm : Measurable (fun p : (Direction N → ℝ) × (BridgeFamily N × BridgeFamily N) =>
      splitAt N β γ X Z (cutPosition N β γ X Z p.1,p.2)) :=
    hsplit.comp (((continuous_cutPosition N β γ X Z).measurable.comp measurable_fst).prodMk
      measurable_snd)
  rw [bind_parameter_map _ _ hm, ← Measure.prodAssoc_prod,
    Measure.map_map hm MeasurableEquiv.prodAssoc.measurable]
  rfl

theorem measurable_endpointWeight (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
  unfold endpointWeight
  apply Finset.measurable_prod
  intro i hi
  exact (((continuous_heatDensity β).comp
    ((by fun_prop : Continuous (fun p : Start N × Start N => p.2 i - p.1 i)))).measurable).ennreal_ofReal

theorem splitKernel_eq (N : ℕ) (β γ : Duration) (X Z Y : Start N) :
    ((euclideanBridge N β X Y).prod (euclideanBridge N γ Y Z)).map
      (fun p => (Y,p.1,p.2)) =
      (endpointWeight N β X Y * endpointWeight N γ Y Z) • splitKernel N β γ X Z Y := by
  let : IsProbabilityMeasure (familyLaw N) := family_probability N
  let : IsProbabilityMeasure (normalizedEuclideanBridge N γ Y Z) := by
    rw [normalizedBridge_eq]
    infer_instance
  have hβ : Measurable (physicalPaths N β X Y) :=
    ((continuous_physicalPaths N β).comp
      ((continuous_const (y := (X,Y))).prodMk continuous_id)).measurable
  have hγ : Measurable (physicalPaths N γ Y Z) :=
    ((continuous_physicalPaths N γ).comp
      ((continuous_const (y := (Y,Z))).prodMk continuous_id)).measurable
  unfold euclideanBridge
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ (by fun_prop), normalizedBridge_eq, normalizedBridge_eq,
    Measure.map_prod_map _ _ hβ hγ,
    Measure.map_map (by fun_prop) (hβ.prodMap hγ)]
  rfl

theorem euclidean_split (N : ℕ) (β γ : Duration) (X Z : Start N) :
    (euclideanBridge N (addDuration β γ) X Z).map (splitEuclidean N β γ) =
      splitBridgeMeasure N β γ X Z := by
  have hK := measurable_splitKernel N β γ X Z
  have hw : Measurable (fun Y : Start N => endpointWeight N β X Y * endpointWeight N γ Y Z) := by
    unfold endpointWeight heatDensity
    fun_prop
  rw [euclideanBridge, Measure.map_smul _ (continuous_splitEuclidean N β γ).measurable.aemeasurable,
    normalized_split_bind, ← Measure.bind_smul _ _ hK.aemeasurable,
    weighted_cutLaw, bind_density _ hw hK]
  unfold splitBridgeMeasure
  apply congrArg ((configurationLebesgue N).bind)
  funext Y
  exact (splitKernel_eq N β γ X Z Y).symm

theorem SplitFiniteDimensionalStatement_holds :
    SFLean.Full.Defs.Paths.SplitFiniteDimensionalStatement := by
  intro hprojection N β γ X Z n m u v
  exact congrArg (fun μ => μ.map (splitObservation N n m u v)) (euclidean_split N β γ X Z)

end SFLean.Full.W.PATH018

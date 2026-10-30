module

public import SFLean.W.UFK02S.BridgeDensity
public import SFLean.W.PATH018.Split

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.PATH018 (cutTime measurable_parameter_map bind_parameter_map bind_map_left
  bind_density)

set_option autoImplicit false

def euclideanBridge (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) (X Y : Euclidean ι) : Measure C(Time, Euclidean ι) :=
  endpointWeight ι β X Y • normalizedBridge ι β X Y

def splitBridgeMeasure (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (X Z : Euclidean ι) : Measure (SplitSpace ι) :=
  (euclideanLaw ι).bind (fun Y =>
    ((euclideanBridge ι β X Y).prod (euclideanBridge ι γ Y Z)).map
      (fun p => (Y, p.1, p.2)))

def splitAt (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι)
    (p : Euclidean ι × (BridgeFamily ι × BridgeFamily ι)) : SplitSpace ι :=
  (p.1, physicalPaths ι β X p.1 p.2.1, physicalPaths ι γ p.1 Z p.2.2)

theorem continuous_splitAt (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    Continuous (splitAt ι β γ X Z) := by
  unfold splitAt
  exact continuous_fst.prodMk
    (((continuous_physicalPaths ι β).comp
      ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_physicalPaths ι γ).comp
      ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_snd))))

def splitKernel (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z Y : Euclidean ι) : Measure (SplitSpace ι) :=
  ((familyLaw ι).prod (familyLaw ι)).map (fun b => splitAt ι β γ X Z (Y,b))

theorem measurable_splitKernel (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    Measurable (splitKernel ι β γ X Z) := by
  let : IsProbabilityMeasure (familyLaw ι) := family_probability ι
  exact measurable_parameter_map ((familyLaw ι).prod (familyLaw ι))
    (continuous_splitAt ι β γ X Z).measurable

theorem normalized_split_bind (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    (normalizedBridge ι (addDuration β γ) X Z).map (splitEuclidean ι β γ) =
      (cutLaw ι β γ X Z).bind (splitKernel ι β γ X Z) := by
  let : IsProbabilityMeasure (familyLaw ι) := family_probability ι
  let : IsProbabilityMeasure (cutGaussian ι (cutTime β γ)) :=
    cutGaussian_probability ι (cutTime β γ)
  have hsplit := (continuous_splitAt ι β γ X Z).measurable
  rw [normalized_split_law, cutLaw,
    bind_map_left _ (continuous_cutPosition ι β γ X Z).measurable
      (measurable_splitKernel ι β γ X Z)]
  change _ = (cutGaussian ι (cutTime β γ)).bind
    (fun z => ((familyLaw ι).prod (familyLaw ι)).map
      (fun b => splitAt ι β γ X Z (cutPosition ι β γ X Z z,b)))
  have hm : Measurable (fun p : (ι → ℝ) × (BridgeFamily ι × BridgeFamily ι) =>
      splitAt ι β γ X Z (cutPosition ι β γ X Z p.1,p.2)) :=
    hsplit.comp (((continuous_cutPosition ι β γ X Z).measurable.comp measurable_fst).prodMk
      measurable_snd)
  rw [bind_parameter_map _ _ hm, ← Measure.prodAssoc_prod,
    Measure.map_map hm MeasurableEquiv.prodAssoc.measurable]
  rfl

theorem splitKernel_eq (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z Y : Euclidean ι) :
    ((euclideanBridge ι β X Y).prod (euclideanBridge ι γ Y Z)).map
      (fun p => (Y,p.1,p.2)) =
      (endpointWeight ι β X Y * endpointWeight ι γ Y Z) • splitKernel ι β γ X Z Y := by
  let : IsProbabilityMeasure (familyLaw ι) := family_probability ι
  let : IsProbabilityMeasure (normalizedBridge ι γ Y Z) := by
    rw [normalizedBridge]
    infer_instance
  have hβ : Measurable (physicalPaths ι β X Y) :=
    ((continuous_physicalPaths ι β).comp
      ((continuous_const (y := (X,Y))).prodMk continuous_id)).measurable
  have hγ : Measurable (physicalPaths ι γ Y Z) :=
    ((continuous_physicalPaths ι γ).comp
      ((continuous_const (y := (Y,Z))).prodMk continuous_id)).measurable
  unfold euclideanBridge
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ (by fun_prop), normalizedBridge, normalizedBridge,
    Measure.map_prod_map _ _ hβ hγ,
    Measure.map_map (by fun_prop) (hβ.prodMap hγ)]
  rfl

theorem euclidean_split (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    (euclideanBridge ι (addDuration β γ) X Z).map (splitEuclidean ι β γ) =
      splitBridgeMeasure ι β γ X Z := by
  have hK := measurable_splitKernel ι β γ X Z
  have hw : Measurable (fun Y : Euclidean ι => endpointWeight ι β X Y * endpointWeight ι γ Y Z) := by
    exact (show Measurable (endpointWeight ι β X) from
      (measurable_endpointWeight ι β).of_uncurry_left).mul
      (show Measurable (fun Y => endpointWeight ι γ Y Z) from
        (measurable_endpointWeight ι γ).of_uncurry_right)
  rw [euclideanBridge, Measure.map_smul _ (continuous_splitEuclidean ι β γ).measurable.aemeasurable,
    normalized_split_bind, ← Measure.bind_smul _ _ hK.aemeasurable,
    weighted_cutLaw, bind_density _ hw hK]
  unfold splitBridgeMeasure
  apply congrArg ((euclideanLaw ι).bind)
  funext Y
  exact (splitKernel_eq ι β γ X Z Y).symm

end SFLean.Full.W.UFK02S

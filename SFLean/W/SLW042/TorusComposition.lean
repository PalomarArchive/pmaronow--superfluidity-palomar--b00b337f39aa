module

public import SFLean.W.SLW042.PhysicalBridges
public import SFLean.W.SLW042.EuclideanComposition
public import SFLean.W.PATH010.Representative

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem measurable_finite_prod_map {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : A → Measure B) (ν : A → Measure C)
    (hμ : Measurable μ) (hν : Measurable ν)
    (hμf : ∀ a, IsFiniteMeasure (μ a)) (hνf : ∀ a, IsFiniteMeasure (ν a))
    (f : B × C → D) (hf : Measurable f) :
    Measurable (fun a => ((μ a).prod (ν a)).map f) :=
  (Measure.measurable_map f hf).comp (SFLean.Full.W.PATH012.measurable_family_prod hμ hν hμf hνf)

def projectedBridge (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    Measure (ConfigurationPath N L) := (euclideanBridge N s Y Z).map (projectedPath N L)

theorem projectedBridge_finite (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    IsFiniteMeasure (projectedBridge N L s Y Z) := by
  letI := SFLean.Full.W.PATH012.euclideanBridge_finite N s Y Z
  exact Measure.isFiniteMeasure_map _ _

theorem measurable_projectedBridge (N : ℕ) (L : Length) (s : Duration) :
    Measurable (fun c : Start N × Start N => projectedBridge N L s c.1 c.2) :=
  (Measure.measurable_map _ (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable).comp
    (SFLean.Full.W.PATH030.measurable_euclideanBridge N s)

theorem torus_composition_euclidean_cut (N : ℕ) (L : Length) (a : ℝ)
    (s t : Duration) (Y Z : Start N) :
    (configurationLebesgue N).bind (fun U =>
      ((projectedBridge N L s Y U).prod (torusBridge N L t U Z)).map
        (concatPaths (torusGas N L a) s t)) = torusBridge N L (addDuration s t) Y Z := by
  let P := concatPaths (torusGas N L a) s t
  have hP : Measurable P := measurable_concatPaths _ _ _
  let K : Sector N → Start N → Measure (ConfigurationPath N L) := fun k U =>
    ((projectedBridge N L s Y U).prod
      (projectedBridge N L t U (liftedEndpoint N L Z k))).map P
  have hK (k : Sector N) : Measurable (K k) :=
    measurable_finite_prod_map _ _ (measurable_projectedBridge N L s).of_uncurry_left
      (measurable_projectedBridge N L t).of_uncurry_right
      (projectedBridge_finite N L s Y) (fun U => projectedBridge_finite N L t U _) P hP
  have he (U : Start N) :
      ((projectedBridge N L s Y U).prod (torusBridge N L t U Z)).map P =
        Measure.sum (fun k => K k U) := by
    letI := projectedBridge_finite N L s Y U
    letI (k : Sector N) := projectedBridge_finite N L t U (liftedEndpoint N L Z k)
    change ((projectedBridge N L s Y U).prod
      (Measure.sum (fun k => projectedBridge N L t U (liftedEndpoint N L Z k)))).map P = _
    rw [Measure.prod_sum_right, Measure.map_sum hP.aemeasurable]
  change (configurationLebesgue N).bind (fun U =>
    ((projectedBridge N L s Y U).prod (torusBridge N L t U Z)).map P) = _
  simp_rw [he]
  rw [SFLean.Full.W.PATH030.bind_sum_right _ _ hK]
  unfold torusBridge
  congr 1
  funext k
  exact projected_euclidean_composition N L a s t Y (liftedEndpoint N L Z k)

theorem torus_composition_cube_cut (N : ℕ) (L : Length) (a : ℝ)
    (s t : Duration) (Y Z : Start N) :
    (startLaw N L).bind (fun U =>
      ((torusBridge N L s Y U).prod (torusBridge N L t U Z)).map
        (concatPaths (torusGas N L a) s t)) = torusBridge N L (addDuration s t) Y Z := by
  let P := concatPaths (torusGas N L a) s t
  have hP : Measurable P := measurable_concatPaths _ _ _
  let K : Start N → Measure (ConfigurationPath N L) := fun U =>
    ((projectedBridge N L s Y U).prod (torusBridge N L t U Z)).map P
  have hK : Measurable K := measurable_finite_prod_map _ _
    (measurable_projectedBridge N L s).of_uncurry_left
    (SFLean.Full.W.PATH030.measurable_torusBridge N L t).of_uncurry_right
    (projectedBridge_finite N L s Y) (fun U => torusBridge_finite N L t U Z) P hP
  have hT : Measurable (fun U : Start N =>
      ((torusBridge N L s Y U).prod (torusBridge N L t U Z)).map P) :=
    measurable_finite_prod_map _ _
      (SFLean.Full.W.PATH030.measurable_torusBridge N L s).of_uncurry_left
      (SFLean.Full.W.PATH030.measurable_torusBridge N L t).of_uncurry_right
      (torusBridge_finite N L s Y) (fun U => torusBridge_finite N L t U Z) P hP
  rw [← torus_composition_euclidean_cut N L a s t Y Z]
  ext B hB
  rw [Measure.bind_apply hB hT.aemeasurable, Measure.bind_apply hB hK.aemeasurable]
  rw [SFLean.Full.W.PATH012.lintegral_configuration_tiling N L (fun U => K U B)
    ((Measure.measurable_coe hB).comp hK)]
  have hperiod (U : Start N) (k : Sector N) :
      torusBridge N L t (liftedEndpoint N L U k) Z = torusBridge N L t U Z := by
    exact SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds N L t _ _ U Z
      (SFLean.Full.W.PATH012.project_liftedEndpoint N L U k) rfl
  have hsum (U : Start N) :
      ((torusBridge N L s Y U).prod (torusBridge N L t U Z)).map P =
        Measure.sum (fun k => K (liftedEndpoint N L U k)) := by
    letI := torusBridge_finite N L t U Z
    rw [torusBridge, Measure.prod_sum_left, Measure.map_sum hP.aemeasurable]
    congr 1
    funext k
    dsimp only [K, projectedBridge]
    rw [hperiod]
  simp_rw [hsum, Measure.sum_apply _ hB]
  rw [lintegral_tsum]
  intro k
  exact ((Measure.measurable_coe hB).comp
    (hK.comp (f := fun U : Start N => liftedEndpoint N L U k) (by unfold liftedEndpoint; fun_prop))).aemeasurable

theorem freeBinary_formula {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X)
    (hm : ∀ s, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z))
    (s t : Duration) (Y Z : Config N X) :
    ((G.spatial.bind (fun U => ((G.bridge s Y U).prod (G.bridge t U Z)).map
      (fun p => binaryCat G s t (identityCode N,p.1) (identityCode N,p.2)))).map Prod.snd) =
      (G.spatial.bind (fun U => (G.bridge s Y U).prod (G.bridge t U Z))).map (concatPaths G s t) := by
  let F : Config N X → Measure (SlabPath N X × SlabPath N X) := fun U =>
    (G.bridge s Y U).prod (G.bridge t U Z)
  let C : SlabPath N X × SlabPath N X → Slab N X := fun p =>
    binaryCat G s t (identityCode N,p.1) (identityCode N,p.2)
  have hF : Measurable F := SFLean.Full.W.PATH012.measurable_family_prod
    (hm s).of_uncurry_left (hm t).of_uncurry_right (hf s Y) (fun U => hf t U Z)
  have hC : Measurable C := (measurable_binaryCat G s t).comp
    ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hFC : Measurable (fun U => (F U).map C) := (Measure.measurable_map C hC).comp hF
  rw [SFLean.Full.W.PATH030.map_bind_eq _ _ hFC _ measurable_snd,
    SFLean.Full.W.PATH030.map_bind_eq _ _ hF _ (measurable_concatPaths G s t)]
  congr 1
  funext U
  rw [Measure.map_map measurable_snd hC]
  rfl

theorem freeBinaryBridge : FreeBinaryBridgeStatement := by
  constructor
  · intro N L a h s t Y Z _ _
    let G := torusGas N L a
    let P := concatPaths G s t
    have hm := bridgeFamilyMeasurable.1 N L a h
    have hf := physical_bridge_finite.1 N L a h
    rw [freeBinary_formula G hm hf]
    let F : Configuration N L → Measure (ConfigurationPath N L × ConfigurationPath N L) :=
      fun U => (G.bridge s Y U).prod (G.bridge t U Z)
    have hF : Measurable F := SFLean.Full.W.PATH012.measurable_family_prod
      (hm s).of_uncurry_left (hm t).of_uncurry_right (hf s Y) (fun U => hf t U Z)
    let Q : Configuration N L → Measure (ConfigurationPath N L) := fun U => (F U).map P
    have hQ : Measurable Q := (Measure.measurable_map P (measurable_concatPaths G s t)).comp hF
    rw [SFLean.Full.W.PATH030.map_bind_eq _ _ hF _ (measurable_concatPaths G s t)]
    change (torusLebesgue N L).bind Q = _
    rw [torusLebesgue, SFLean.Full.W.PATH030.bind_map_eq _ _
      (by unfold projectConfiguration project; fun_prop) _ hQ]
    have hr := SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    have he (U : Start N) : Q (projectConfiguration N L U) =
        ((torusBridge N L s (representative N L Y) U).prod
          (torusBridge N L t U (representative N L Z))).map P := by
      dsimp only [Q, F, G, torusGas]
      rw [hr N L s _ _ (representative N L Y) U rfl
        (SFLean.Full.W.PATH012.project_representative N L (projectConfiguration N L U))]
      rw [hr N L t _ _ U (representative N L Z)
        (SFLean.Full.W.PATH012.project_representative N L (projectConfiguration N L U)) rfl]
    simp_rw [he]
    exact torus_composition_cube_cut N L a s t (representative N L Y) (representative N L Z)
  · intro N L a Ω x₀ h s t Y Z _ _
    rw [freeBinary_formula (containerGas N L a Ω x₀)
      (bridgeFamilyMeasurable.2 N L a Ω x₀ h) (physical_bridge_finite.2 N L a Ω x₀ h)]
    exact euclidean_free_composition N L a Ω x₀ s t Y Z

end SFLean.Full.W.SLW042

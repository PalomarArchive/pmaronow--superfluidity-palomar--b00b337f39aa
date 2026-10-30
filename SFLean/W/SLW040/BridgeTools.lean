module

public import SFLean.W.SLW040.Pasting
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH025.KernelBorel

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.SLW040

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem measurable_measure_sum {I A B : Type*} [Countable I]
    [MeasurableSpace A] [MeasurableSpace B] (K : I → A → Measure B)
    (hK : ∀ i, Measurable (K i)) : Measurable (fun a => Measure.sum (fun i => K i a)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [Measure.sum_apply _ hS]
  exact Measurable.tsum (fun i => (Measure.measurable_coe hS).comp (hK i))

theorem bind_sum_right {I A B : Type*} [Countable I]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (K : I → A → Measure B)
    (hK : ∀ i, Measurable (K i)) :
    μ.bind (fun a => Measure.sum (fun i => K i a)) = Measure.sum (fun i => μ.bind (K i)) := by
  ext S hS
  rw [Measure.bind_apply hS (measurable_measure_sum K hK).aemeasurable,
    Measure.sum_apply _ hS]
  simp_rw [Measure.sum_apply _ hS, Measure.bind_apply hS (hK _).aemeasurable]
  exact lintegral_tsum (fun i => ((Measure.measurable_coe hS).comp (hK i)).aemeasurable)

theorem measurable_sum_prod {I J A B C : Type*} [Countable I] [Countable J]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (K : I → A → Measure B) (H : J → A → Measure C)
    (hK : ∀ i, Measurable (K i)) (hH : ∀ j, Measurable (H j))
    (hKf : ∀ i a, IsFiniteMeasure (K i a)) (hHf : ∀ j a, IsFiniteMeasure (H j a)) :
    Measurable (fun a => (Measure.sum (fun i => K i a)).prod
      (Measure.sum (fun j => H j a))) := by
  letI : ∀ (a : A) (j : J), IsFiniteMeasure (H j a) := fun a j => hHf j a
  simp_rw [Measure.prod_sum]
  exact measurable_measure_sum _ (fun p =>
    SFLean.Full.W.PATH012.measurable_family_prod (hK p.1) (hH p.2) (hKf p.1) (hHf p.2))

theorem euclidean_finite (N : ℕ) (s : Duration) (Y Z : Start N) :
    IsFiniteMeasure (euclideanBridge N s Y Z) :=
  SFLean.Full.W.PATH012.euclideanBridge_finite N s Y Z

theorem measurable_euclidean_product (N : ℕ) (s t : Duration) (Y Z : Start N) :
    Measurable (fun U => (euclideanBridge N s Y U).prod (euclideanBridge N t U Z)) :=
  SFLean.Full.W.PATH012.measurable_family_prod
    ((SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds N s).of_uncurry_left)
    ((SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds N t).of_uncurry_right)
    (fun U => euclidean_finite N s Y U) (fun U => euclidean_finite N t U Z)

theorem euclidean_splitPair (N : ℕ) (s t : Duration) (Y Z : Start N) :
    (euclideanBridge N (addDuration s t) Y Z).map (splitPair s t) =
      (configurationLebesgue N).bind
        (fun U => (euclideanBridge N s Y U).prod (euclideanBridge N t U Z)) := by
  letI : ∀ U, IsFiniteMeasure (euclideanBridge N s Y U) := fun U => euclidean_finite N s Y U
  letI : ∀ U, IsFiniteMeasure (euclideanBridge N t U Z) := fun U => euclidean_finite N t U Z
  have hprod := measurable_euclidean_product N s t Y Z
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  have h := congrArg (fun μ => μ.map Prod.snd)
    (SFLean.Full.W.PATH018.euclidean_split N s t Y Z)
  change ((euclideanBridge N (addDuration s t) Y Z).map (splitEuclidean N s t)).map Prod.snd =
    ((configurationLebesgue N).bind (fun U =>
      ((euclideanBridge N s Y U).prod (euclideanBridge N t U Z)).map (Prod.mk U))).map
        Prod.snd at h
  rw [Measure.map_map measurable_snd
    (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable,
    map_bind_eq _ _ hatt _ measurable_snd] at h
  simp only [Measure.map_map measurable_snd measurable_prodMk_left,
    Function.comp_def, Measure.map_id] at h
  have he : (fun x : ContainerPath N => (splitEuclidean N s t x).2) = splitPair s t := by
    funext x
    apply Prod.ext <;> ext u i <;> rfl
  simpa only [he, show (fun x : ContainerPath N × ContainerPath N => x) = id from rfl,
    Measure.map_id] using h

theorem euclidean_paste (N : ℕ) (G : Gas N R3) (s t : Duration) (Y Z : Start N) :
    ((configurationLebesgue N).bind
      (fun U => (euclideanBridge N s Y U).prod (euclideanBridge N t U Z))).map
        (identityPaste G s t) = euclideanBridge N (addDuration s t) Y Z := by
  rw [← euclidean_splitPair, Measure.map_map (measurable_identityPaste G s t)
    (continuous_splitPair s t).measurable]
  have he : identityPaste G s t ∘ splitPair s t = id := funext (identityPaste_splitPair G s t)
  rw [he, Measure.map_id]

def projectedBridge (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    Measure (ConfigurationPath N L) :=
  (euclideanBridge N s Y Z).map (projectedPath N L)

theorem projectedBridge_finite (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    IsFiniteMeasure (projectedBridge N L s Y Z) := by
  letI := euclidean_finite N s Y Z
  unfold projectedBridge
  infer_instance

theorem measurable_projectedBridge (N : ℕ) (L : Length) (s : Duration) :
    Measurable (fun p : Start N × Start N => projectedBridge N L s p.1 p.2) :=
  (Measure.measurable_map _ (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable).comp
    (SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds N s)

theorem measurable_projectedBridge_left (N : ℕ) (L : Length) (s : Duration) (Y : Start N) :
    Measurable (projectedBridge N L s Y) :=
  (measurable_projectedBridge N L s).of_uncurry_left

theorem measurable_projectedBridge_right (N : ℕ) (L : Length) (s : Duration) (Z : Start N) :
    Measurable (fun Y => projectedBridge N L s Y Z) :=
  (measurable_projectedBridge N L s).of_uncurry_right

theorem measurable_lift (N : ℕ) (L : Length) (k : Sector N) :
    Measurable (fun Y : Start N => liftedEndpoint N L Y k) := by
  unfold liftedEndpoint
  fun_prop

theorem measurable_sector_product (N : ℕ) (L : Length) (s t : Duration)
    (Y Z : Start N) (k l : Sector N) :
    Measurable (fun U => (projectedBridge N L s Y (liftedEndpoint N L U k)).prod
      (projectedBridge N L t U (liftedEndpoint N L Z l))) := by
  apply SFLean.Full.W.PATH012.measurable_family_prod
    (μ := fun U => projectedBridge N L s Y (liftedEndpoint N L U k))
    (ν := fun U => projectedBridge N L t U (liftedEndpoint N L Z l))
  · exact (measurable_projectedBridge_left N L s Y).comp (measurable_lift N L k)
  · exact measurable_projectedBridge_right N L t (liftedEndpoint N L Z l)
  · intro U
    exact projectedBridge_finite N L s Y _
  · intro U
    exact projectedBridge_finite N L t U _

theorem measurable_torus_product (N : ℕ) (L : Length) (s t : Duration) (Y Z : Start N) :
    Measurable (fun U => (torusBridge N L s Y U).prod (torusBridge N L t U Z)) := by
  apply measurable_sum_prod
    (fun k U => projectedBridge N L s Y (liftedEndpoint N L U k))
    (fun k U => projectedBridge N L t U (liftedEndpoint N L Z k))
  · intro k
    exact (measurable_projectedBridge_left N L s Y).comp (measurable_lift N L k)
  · intro k
    exact measurable_projectedBridge_right N L t (liftedEndpoint N L Z k)
  · intro k U
    exact projectedBridge_finite N L s Y _
  · intro k U
    exact projectedBridge_finite N L t U _

theorem measurable_mixed_product (N : ℕ) (L : Length) (s t : Duration) (Y Z : Start N) :
    Measurable (fun U => (projectedBridge N L s Y U).prod (torusBridge N L t U Z)) := by
  letI : ∀ (U : Start N) (k : Sector N),
      IsFiniteMeasure (projectedBridge N L t U (liftedEndpoint N L Z k)) :=
    fun U k => projectedBridge_finite N L t U _
  change Measurable (fun U => (projectedBridge N L s Y U).prod
    (Measure.sum (fun k => projectedBridge N L t U (liftedEndpoint N L Z k))))
  simp_rw [Measure.prod_sum_right]
  exact measurable_measure_sum _ (fun k =>
    SFLean.Full.W.PATH012.measurable_family_prod
      (measurable_projectedBridge_left N L s Y)
      (measurable_projectedBridge_right N L t (liftedEndpoint N L Z k))
      (fun U => projectedBridge_finite N L s Y U) (fun U => projectedBridge_finite N L t U _))

end SFLean.Full.W.SLW040

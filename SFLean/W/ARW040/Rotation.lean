module

public import SFLean.Full.Area.RotationNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.ARW040
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem measurable_rotateConfiguration (N : ℕ) (Q : Orthogonal) :
    Measurable (rotateConfiguration N Q) := by
  exact (by unfold rotateConfiguration; fun_prop : Continuous (rotateConfiguration N Q)).measurable

theorem measurable_rotateContainerPath (N : ℕ) (Q : Orthogonal) :
    Measurable (rotateContainerPath N Q) := by
  exact (ContinuousMap.continuous_postcomp
    (⟨rotateConfiguration N Q, by unfold rotateConfiguration; fun_prop⟩ :
      C(Start N, Start N))).measurable

theorem measurable_rotateSample (N : ℕ) (Q : Orthogonal) :
    Measurable (rotateSample N Q) := by
  exact measurable_fst.prodMk ((measurable_rotateContainerPath N Q).comp measurable_snd)

theorem measurePreserving_bind {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} {r : A → B} {s : C → D}
    {κ : A → Measure C} {η : B → Measure D}
    (hr : MeasurePreserving r μ ν) (hs : Measurable s)
    (hκ : Measurable κ) (hη : Measurable η)
    (h : ∀ x, (κ x).map s = η (r x)) :
    MeasurePreserving s (μ.bind κ) (ν.bind η) := by
  refine ⟨hs, ?_⟩
  calc
    (μ.bind κ).map s = (μ.map (fun x => (κ x).map s)).join := by
      unfold Measure.bind
      rw [← Measure.join_map_map hs,
        Measure.map_map (Measure.measurable_map s hs) hκ]
      rfl
    _ = (μ.map (fun x => η (r x))).join := by simp_rw [h]
    _ = ((μ.map r).map η).join := by rw [Measure.map_map hη hr.measurable]; rfl
    _ = ν.bind η := by rw [hr.map_eq]; rfl

theorem rotateConfiguration_injective (N : ℕ) (Q : Orthogonal) :
    Function.Injective (rotateConfiguration N Q) := by
  intro X Y h
  funext i
  exact Q.injective (congrFun h i)

theorem isOpen_rotatedContainer (Q : Orthogonal) {Ω : Set R3} (hΩ : IsOpen Ω) :
    IsOpen (rotatedContainer Q Ω) :=
  Q.toHomeomorph.isOpenMap _ hΩ

theorem configuration_restricted_rotation
    (hgeometry : ConfigurationRotationGeometryStatement)
    (hdom : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (Q : Orthogonal) (hΩ : IsOpen Ω) :
    MeasurePreserving (rotateConfiguration N Q)
      ((configurationLebesgue N).restrict (containerAllowed N L a Ω))
      ((configurationLebesgue N).restrict (containerAllowed N L a (rotatedContainer Q Ω))) := by
  obtain ⟨hpres, himage, _⟩ := hgeometry N L a Ω Q hΩ
  have hpre : rotateConfiguration N Q ⁻¹'
      containerAllowed N L a (rotatedContainer Q Ω) = containerAllowed N L a Ω := by
    rw [← himage, Set.preimage_image_eq _ (rotateConfiguration_injective N Q)]
  have hm := (hdom.2 N L a (rotatedContainer Q Ω) (isOpen_rotatedContainer Q hΩ)).1
  simpa only [hpre] using hpres.restrict_preimage hm.measurableSet

def tagPermutation (N : ℕ) (π : Equiv.Perm (Fin N)) :
    ContainerPath N → ContainerSample N := fun x => (⟨π, π.bijective⟩, x)

theorem measurable_tagPermutation (N : ℕ) (π : Equiv.Perm (Fin N)) :
    Measurable (tagPermutation N π) :=
  measurable_const.prodMk measurable_id

theorem measurable_sector_bridge (hkernel : EuclideanKernelMeasurableStatement)
    (N : ℕ) (t : Duration) (π : Equiv.Perm (Fin N)) :
    Measurable (fun X : Start N => euclideanBridge N t X (fun i => X (π i))) :=
  (hkernel N t).comp (f := fun X : Start N => (X, fun i => X (π i)))
    (measurable_id.prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (π i)))

theorem measurable_sector_kernel (hkernel : EuclideanKernelMeasurableStatement)
    (N : ℕ) (t : Duration) (π : Equiv.Perm (Fin N)) :
    Measurable (fun X : Start N => (euclideanBridge N t X (fun i => X (π i))).map
      (tagPermutation N π)) :=
  (Measure.measurable_map _ (measurable_tagPermutation N π)).comp
    (measurable_sector_bridge hkernel N t π)

theorem containerSector_rotation
    (hgeometry : ConfigurationRotationGeometryStatement)
    (hproduct : ProductBridgeRotationStatement) (hbridge : BridgeRotationStatement)
    (hkernel : EuclideanKernelMeasurableStatement) (hdom : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (t : Duration) (Q : Orthogonal)
    (hΩ : IsOpen Ω) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (rotateSample N Q) (containerSectorLaw N L a Ω t π)
      (containerSectorLaw N L a (rotatedContainer Q Ω) t π) := by
  have hcfg := configuration_restricted_rotation hgeometry hdom N L a Ω Q hΩ
  have hs := measurable_rotateSample N Q
  have htag := measurable_tagPermutation N π
  have hpath := measurable_rotateContainerPath N Q
  unfold containerSectorLaw
  refine measurePreserving_bind (r := rotateConfiguration N Q) hcfg hs
    (measurable_sector_kernel hkernel N t π) (measurable_sector_kernel hkernel N t π) ?_
  intro X
  change ((euclideanBridge N t X (fun i => X (π i))).map (tagPermutation N π)).map
      (rotateSample N Q) = _
  rw [Measure.map_map hs htag]
  calc
    (euclideanBridge N t X (fun i => X (π i))).map
        (rotateSample N Q ∘ tagPermutation N π) =
      (euclideanBridge N t X (fun i => X (π i))).map
        (tagPermutation N π ∘ rotateContainerPath N Q) := rfl
    _ = ((euclideanBridge N t X (fun i => X (π i))).map
        (rotateContainerPath N Q)).map (tagPermutation N π) :=
      (Measure.map_map htag hpath).symm
    _ = _ := by
      rw [(hproduct hbridge N Q t X (fun i => X (π i))).map_eq]
      rfl

theorem RawContainerRotationStatement_holds :
    SFLean.Full.Area.RawContainerRotationStatement := by
  intro hgeometry hproduct hbridge hkernel hdom N L a Ω t Q hΩ
  have hs := measurable_rotateSample N Q
  have hsum : MeasurePreserving (rotateSample N Q)
      (Measure.sum fun π => containerSectorLaw N L a Ω t π)
      (Measure.sum fun π => containerSectorLaw N L a (rotatedContainer Q Ω) t π) := by
    refine ⟨hs, ?_⟩
    rw [Measure.map_sum hs.aemeasurable]
    congr 1
    funext π
    exact (containerSector_rotation hgeometry hproduct hbridge hkernel hdom
      N L a Ω t Q hΩ π).map_eq
  have hevent : rotateSample N Q ⁻¹'
      {s : ContainerSample N | s.2 ∈ containerSurvives N L a (rotatedContainer Q Ω)} =
      {s : ContainerSample N | s.2 ∈ containerSurvives N L a Ω} := by
    ext s
    exact (hgeometry N L a Ω Q hΩ).2.2 s.2
  have hm : MeasurableSet
      {s : ContainerSample N | s.2 ∈ containerSurvives N L a (rotatedContainer Q Ω)} :=
    ((hdom.2 N L a (rotatedContainer Q Ω) (isOpen_rotatedContainer Q hΩ)).2.measurableSet).preimage
      measurable_snd
  have hrestricted := hsum.restrict_preimage hm
  rw [hevent] at hrestricted
  exact hrestricted.smul_measure ((N.factorial : ℝ≥0∞)⁻¹)

end SFLean.Full.W.ARW040

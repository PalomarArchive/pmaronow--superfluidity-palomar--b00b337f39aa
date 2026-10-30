module

public import SFLean.W.F2SAN006.Kernels

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.F2SAN006
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

theorem positionLaw_sfinite (g : Geometry) (N : ℕ) : SFinite (positionLaw g N) := by
  cases g <;> simp only [positionLaw, startLaw, configurationLebesgue, euclideanLebesgue] <;>
    infer_instance

theorem allowed_container (U : Set R3) (N : ℕ) (r : ℝ) :
    SFLean.Full.Thermal.Slab.allowed (.container U) N r = containerAllowed N unitLength r U := by
  simp only [SFLean.Full.Thermal.Slab.allowed, physicalRegion, distance,
    containerAllowed, dilatedContainer, unitLength, one_smul, image_id']

theorem allowed_torus (L : Length) (N : ℕ) (r : ℝ) :
    SFLean.Full.Thermal.Slab.allowed (.torus L) N r =
      projectConfiguration N L ⁻¹' SFLean.Full.Defs.Paths.allowed N L r := by
  ext x
  simp [SFLean.Full.Thermal.Slab.allowed, physicalRegion, distance,
    SFLean.Full.Defs.Paths.allowed, projectConfiguration]

theorem allowed_open (g : Geometry) (N : ℕ) (r : ℝ)
    (hg : IsOpen (physicalRegion g)) : IsOpen (SFLean.Full.Thermal.Slab.allowed g N r) := by
  cases g with
  | container U =>
    rw [allowed_container]
    exact (PATH013.DomainMeasurableStatement_holds.2 N unitLength r U hg).1
  | torus L =>
    rw [allowed_torus]
    exact (PATH013.DomainMeasurableStatement_holds.1 N L r).1.preimage
      (PATH024.continuous_projectConfiguration N L)

theorem labelled_torus_project (L : Length) (N : ℕ) (r u : ℝ) (X Y : Start N) :
    labelledKernel (.torus L) N r u X Y = killedKernel N L r (duration u)
      (projectConfiguration N L X) (projectConfiguration N L Y) := by
  rw [labelled_torus]
  exact (PATH012.killedKernel_eq_of_representatives
    PATH010.BridgeRepresentativeStatement_holds N L r (duration u) _ _ X Y rfl rfl).symm

theorem symmetric_torus_project (L : Length) (N : ℕ) (r u : ℝ) (X Y : Start N) :
    symmetricKernel (.torus L) N r u X Y = symmetrizedKernel N L r (duration u)
      (projectConfiguration N L X) (projectConfiguration N L Y) := by
  simp only [symmetricKernel, symmetrizedKernel, labelled_torus_project]
  rfl

theorem symmetric_torus_invariant (L : Length) (N : ℕ) (r u : ℝ)
    (X Y X' Y' : Start N)
    (hX : projectConfiguration N L X = projectConfiguration N L X')
    (hY : projectConfiguration N L Y = projectConfiguration N L Y') :
    symmetricKernel (.torus L) N r u X Y = symmetricKernel (.torus L) N r u X' Y' := by
  rw [symmetric_torus_project, symmetric_torus_project, hX, hY]

theorem kernel_endpoints (g : Geometry) (N : ℕ) (r u v : ℝ) (X Y : Start N) :
    ∀ᵐ x ∂freeBridge g N u X Y,
      symmetricKernel g N r v (x oneTime) (x zeroTime) = symmetricKernel g N r v Y X := by
  cases g with
  | container U =>
    exact (Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N (duration u) X Y).2 _).mono
      fun x hx => by rw [hx.1, hx.2]
  | torus L =>
    apply Measure.ae_sum_iff.mpr
    intro k
    filter_upwards [Measure.ae_smul_measure
      (OAIBridge.euclidean_endpoint N (duration u) X (liftedEndpoint N L Y k)).2
        (endpointWeight N (duration u) X (liftedEndpoint N L Y k))] with x hx
    rw [hx.1, hx.2]
    exact symmetric_torus_invariant L N r v _ _ Y X
      (PATH012.project_liftedEndpoint N L Y k) rfl

theorem labelled_zero_right (g : Geometry) (N : ℕ) (r u : ℝ) (X Y : Start N)
    (hY : Y ∉ SFLean.Full.Thermal.Slab.allowed g N r) :
    labelledKernel g N r u X Y = 0 := by
  cases g with
  | container U =>
    simp only [labelledKernel, freeBridge, survival_container]
    exact SLW031.container_zero_right N unitLength r U (duration u) X Y
      (by rwa [← allowed_container])
  | torus L =>
    rw [labelled_torus_project]
    exact PATH012.killedKernel_zero_of_endpoint PATH013.DomainMeasurableStatement_holds
      N L r (duration u) _ _ (by simpa only [allowed_torus, mem_preimage] using hY)

theorem measurable_testedENN (P : PathJob) (hg : IsOpen (physicalRegion P.q.geometry)) :
    Measurable (fun p : Start P.q.N × Start P.q.N => P.testedENN p.1 p.2) := by
  have hs := (survival_open P.q.geometry P.q.N (radius P.q) hg).measurableSet
  have hm := Measure.measurable_lintegral ((measurable_weight P).indicator hs)
  have he (X Y : Start P.q.N) : P.testedENN X Y =
      ∫⁻ w, (survival P.q.geometry P.q.N (radius P.q)).indicator P.weight w
        ∂freeBridge P.q.geometry P.q.N (delta P.q) X Y := by
    rw [lintegral_indicator hs]
    rfl
  simp_rw [he]
  exact hm.comp (f := fun p : Start P.q.N × Start P.q.N =>
    freeBridge P.q.geometry P.q.N (delta P.q) p.1 p.2)
      (measurable_freeBridge P.q.geometry P.q.N (delta P.q))

theorem testedENN_zero (P : PathJob) (hg : IsOpen (physicalRegion P.q.geometry))
    (X Y : Start P.q.N) (h : X ∉ SFLean.Full.Thermal.Slab.allowed P.q.geometry P.q.N (radius P.q) ∨
      Y ∉ SFLean.Full.Thermal.Slab.allowed P.q.geometry P.q.N (radius P.q)) :
    P.testedENN X Y = 0 := by
  have hz : labelledKernel P.q.geometry P.q.N (radius P.q) (delta P.q) X Y = 0 := by
    rcases h with hX | hY
    · rw [labelled_symmetry _ _ _ _ hg]
      exact labelled_zero_right _ _ _ _ _ _ hX
    · exact labelled_zero_right _ _ _ _ _ _ hY
  have hm : (freeBridge P.q.geometry P.q.N (delta P.q) X Y).restrict
      (survival P.q.geometry P.q.N (radius P.q)) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [Measure.restrict_apply_univ]
    exact hz
  change (∫⁻ w, P.weight w ∂(freeBridge P.q.geometry P.q.N (delta P.q) X Y).restrict
    (survival P.q.geometry P.q.N (radius P.q))) = 0
  rw [hm, lintegral_zero_measure]

theorem valid_region_open (P : PathJob) (hP : P.Valid) : IsOpen (physicalRegion P.q.geometry) := by
  have hg := hP.2.1.1
  cases he : P.q.geometry with
  | torus L => exact isOpen_univ
  | container U => exact (show geometricRanges (.container U) from he ▸ hg).1

theorem partitionReal_pos (P : PathJob) (hP : P.Valid) : 0 < P.partitionReal :=
  ENNReal.toReal_pos (ne_of_gt hP.2.2.2.2.2.2.2.2.1) (ne_of_lt hP.2.2.2.2.2.2.2.2.2)

end SFLean.Full.W.F2SAN006

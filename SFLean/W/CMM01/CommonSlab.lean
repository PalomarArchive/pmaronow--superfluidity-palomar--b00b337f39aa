module

public import SFLean.W.CMM01.Partition
public import SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

attribute [local irreducible] euclideanBridge freeBridge symmetricKernel

theorem commonPaths_bind (q : Parameters) (hg : IsOpen (physicalRegion q.geometry)) :
    commonPaths q = (partition q)⁻¹ •
      (positionLaw q.geometry q.N).bind (fun X =>
        (positionLaw q.geometry q.N).bind (fun Y =>
          symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Y X •
            (freeBridge q.geometry q.N (delta q) X Y).restrict
              (survival q.geometry q.N (radius q)))) := by
  let μ := positionLaw q.geometry q.N
  let S := survival q.geometry q.N (radius q)
  let B (p : Start q.N × Start q.N) := freeBridge q.geometry q.N (delta q) p.1 p.2
  let k (p : Start q.N × Start q.N) :=
    symmetricKernel q.geometry q.N (radius q) (beta q-delta q) p.2 p.1
  have hS : MeasurableSet S := (F2SAN006.survival_open _ _ _ hg).measurableSet
  have hB : Measurable B := F2SAN006.measurable_freeBridge _ _ _
  have hk : Measurable k := (F2SAN006.measurable_symmetricKernel _ _ _ _ hg).comp
    measurable_swap
  have hR : Measurable (fun p => (B p).restrict S) :=
    SLW028.measurable_measure_restrict hB hS
  have hW : Measurable (fun p => k p • (B p).restrict S) :=
    SLW028.measurable_measure_smul hk hR
  let := F2SAN006.positionLaw_sfinite q.geometry q.N
  have hM := SLW028.measurable_bind_family μ hB
  have hWM := SLW028.measurable_bind_family μ hW
  have hd := F2SAN006.measurable_commonDensity q hg
  have hbridge (X Y : Start q.N) :
      (B (X,Y)).withDensity (F2SAN006.commonDensity q) =
        (partition q)⁻¹ • (k (X,Y) • (B (X,Y)).restrict S) := by
    have heq : F2SAN006.commonDensity q =ᵐ[B (X,Y)]
        S.indicator (fun _ => (partition q)⁻¹ * k (X,Y)) := by
      filter_upwards [F2SAN006.kernel_endpoints q.geometry q.N (radius q)
        (delta q) (beta q-delta q) X Y] with x hx
      change (partition q)⁻¹ *
        symmetricKernel q.geometry q.N (radius q) (beta q-delta q)
          (x oneTime) (x zeroTime) * S.indicator (fun _ => 1) x =
            S.indicator (fun _ => (partition q)⁻¹ * k (X,Y)) x
      rw [hx]
      by_cases hs : x ∈ S
      · simp only [indicator_of_mem hs, mul_one]
        rfl
      · simp only [indicator_of_notMem hs, mul_zero]
    rw [withDensity_congr_ae heq, withDensity_indicator hS, withDensity_const, mul_smul]
  change (μ.bind (fun X => μ.bind (fun Y => B (X,Y)))).withDensity
    (F2SAN006.commonDensity q) = (partition q)⁻¹ • μ.bind (fun X => μ.bind
      (fun Y => k (X,Y) • (B (X,Y)).restrict S))
  rw [DEDUP201.density_bind μ hM hd]
  have hinner (X : Start q.N) :
      (μ.bind (fun Y => B (X,Y))).withDensity (F2SAN006.commonDensity q) =
        (partition q)⁻¹ • μ.bind (fun Y => k (X,Y) • (B (X,Y)).restrict S) := by
    have hrow : Measurable (fun Y => B (X,Y)) :=
      hB.comp (f := fun Y => (X,Y)) (measurable_const.prodMk measurable_id)
    have hwrow : Measurable (fun Y => k (X,Y) • (B (X,Y)).restrict S) :=
      hW.comp (f := fun Y => (X,Y)) (measurable_const.prodMk measurable_id)
    rw [DEDUP201.density_bind μ hrow hd]
    simp_rw [hbridge]
    exact DEDUP201.bind_const_smul μ hwrow (partition q)⁻¹
  simp_rw [hinner]
  exact DEDUP201.bind_const_smul μ hWM (partition q)⁻¹

theorem commonPaths_container_slab (q : Parameters) (L : Length) (Ω : Set R3)
    (hg : q.geometry = .container (dilatedContainer Ω L)) (hΩ : IsOpen Ω)
    (β t : Duration) (hb : beta q = β.val) (hd : delta q = 2*t.val)
    (h : 2*t.val < β.val) :
    commonPaths q =
      SFLean.Full.Challenge.V2.Stiffness.containerSlab q.N L (radius q) Ω β t h := by
  have hβ : duration (beta q) = β := by rw [hb]; exact duration_val β
  have hδ : duration (delta q) = SFLean.Full.Challenge.V2.Stiffness.twice t := by
    rw [hd]
    exact duration_val (SFLean.Full.Challenge.V2.Stiffness.twice t)
  have hv : duration (beta q-delta q) =
      SFLean.Full.Challenge.V2.Stiffness.remainderTime β t h := by
    rw [hb, hd]
    exact duration_val (SFLean.Full.Challenge.V2.Stiffness.remainderTime β t h)
  have hZ : partition q = SFLean.Full.Defs.Paths.containerPartition q.N L (radius q) Ω β := by
    unfold SFLean.Full.Thermal.Slab.partition
    rw [hg, partitionAt_container _ _ _ _ _ hΩ, hβ]
  have hopen : IsOpen (physicalRegion q.geometry) := by
    rw [hg]
    exact isOpenMap_smul₀ L.property.ne' Ω hΩ
  rw [commonPaths_bind q hopen, hg]
  simp only [positionLaw, freeBridge, symmetric_container, survival_container, hδ, hv]
  rw [hZ]
  unfold SFLean.Full.Challenge.V2.Stiffness.containerSlab
  simp only [SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.containerPartition_eq,
    SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.configurationLebesgue_eq,
    SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.euclideanBridge_eq,
    SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.containerSurvives_eq]

theorem CommonSlabDictionaryStatement_holds :
    SFLean.Full.Contrib.CMM.CommonSlabDictionaryStatement := by
  intro s _ q hq
  have h : 2*q.t.val < q.T.val⁻¹ := hq.2.2.2.2.2.2.1
  rw [SFLean.Full.Contrib.SUPC.slab, dite_eq_left h]
  exact commonPaths_container_slab (SFLean.Full.Contrib.SUPC.native q)
    (SFLean.Full.Contrib.SUPC.length q) q.shape rfl hq.1.1
    (SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) q.t rfl rfl h

end SFLean.Full.W.CMM01

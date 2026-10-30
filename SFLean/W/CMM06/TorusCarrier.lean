module

public import SFLean.W.CMM06.Base
public import SFLean.W.DEDUP202.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06.Torus
open SFLean.Full.Contrib.CMM
open SFLean.Full.W.DEDUP202 (cellEquiv cellEquiv_project cellEquiv_physical)
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def labelledEmbedding (a : Application) (L : Length) (ha : (torusJob a L).Valid) :
    OriginalLabelled (torusJob a L).geometry →ₗᵢ[ℂ]
      SFLean.Full.Operators.TorusL2 a.q.N L :=
  (cellEquiv a.q.N L).toLinearIsometry.comp
    (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtensionIsometry
      (startLaw a.q.N L)
      (originalAllowed (torusJob a L).geometry) (AMM17.geometry_colorBounds _ ha).2.2.2.2.1)

def carrierEmbedding (a : Application) (L : Length) (ha : (torusJob a L).Valid) :
    Original (torusJob a L) →ₗᵢ[ℂ]
      SFLean.Full.Operators.TorusL2 a.q.N L :=
  (labelledEmbedding a L ha).comp (originalInclusion (torusJob a L))

theorem labelledEmbedding_project (a : Application) (L : Length) (ha : (torusJob a L).Valid)
    (f : OriginalLabelled (torusJob a L).geometry) :
    (fun X => labelledEmbedding a L ha f
      (projectConfiguration a.q.N L X))
      =ᵐ[(torusJob a L).law] f := by
  apply (cellEquiv_project _ _ _).restrict.trans
  exact (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_coe _ _
    (AMM17.geometry_colorBounds _ ha).2.2.2.2.1 f).restrict.trans
      (indicator_ae_eq_restrict (AMM17.geometry_colorBounds _ ha).2.2.2.2.1)

theorem labelledEmbedding_physical_iff (a : Application) (L : Length) (ha : (torusJob a L).Valid)
    (f : OriginalLabelled (torusJob a L).geometry) :
    labelledEmbedding a L ha f ∈ SFLean.Full.Operators.torusPhysical a.q.N
      L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) ↔
        f ∈ SFLean.Full.Contrib.AMM.originalSymmetric (torusJob a L) := by
  let μ := startLaw a.q.N L
  let A := originalAllowed (torusJob a L).geometry
  have hA := (AMM17.geometry_colorBounds _ ha).2.2.2.2.1
  let z := SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension μ A hA f
  have hz := SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_supported μ A hA f
  have hperm := AMM17.geometry_permutationInvariant (torusJob a L)
  have hset (π : Equiv.Perm (Fin a.q.N)) (X : Start a.q.N) :
      (fun i => X (π i)) ∈ A ↔ X ∈ A := by
    exact SDX004.originalAllowed_reindex (torusJob a L).geometry π X
  rw [original_mem_iff (torusJob a L) ha]
  change cellEquiv _ _ z ∈ _ ↔ _
  rw [cellEquiv_physical]
  constructor
  · rintro ⟨_, hi⟩ π
    exact (SFLean.Full.Challenge.V2.L2Correspondence.invariance_iff μ A hA
      _ (hperm π) (hset π) f).mp (hi π)
  · intro hi
    exact ⟨hz, fun π =>
      (SFLean.Full.Challenge.V2.L2Correspondence.invariance_iff μ A hA
        _ (hperm π) (hset π) f).mpr (hi π)⟩

theorem carrierEmbedding_mem (a : Application) (L : Length) (ha : (torusJob a L).Valid) (f : Original (torusJob a L)) :
    carrierEmbedding a L ha f ∈ SFLean.Full.Operators.torusSpace a.q.N
      L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) := by
  change carrierEmbedding a L ha f ∈
    (SFLean.Full.Operators.torusSpace a.q.N L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) :
        Set (SFLean.Full.Operators.TorusL2 a.q.N L))
  rw [OPW009.TorusCarrierDensityStatement_holds _ _ _
    (PATH013.DomainMeasurableStatement_holds.1 _ _ _).1]
  exact (labelledEmbedding_physical_iff a L ha _).mpr f.property

theorem carrierEmbedding_surjective (a : Application) (L : Length) (ha : (torusJob a L).Valid)
    (g : SFLean.Full.Operators.torusSpace a.q.N L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)) :
    ∃ f : Original (torusJob a L), carrierEmbedding a L ha f = g := by
  let μ := startLaw a.q.N L
  let A := originalAllowed (torusJob a L).geometry
  have hA := (AMM17.geometry_colorBounds _ ha).2.2.2.2.1
  let F := (cellEquiv a.q.N L).symm (g : _)
  have hp : cellEquiv a.q.N L F ∈
      SFLean.Full.Operators.torusPhysical a.q.N L
        (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact OPW009.torusSpace_subset_physical
      (PATH013.DomainMeasurableStatement_holds.1 _ _ _).1 g.property
  have hs := ((cellEquiv_physical _ _ _ F).mp hp).1
  let f := SFLean.Full.Challenge.V2.L2Correspondence.restriction μ A F
  have he : labelledEmbedding a L ha f = (g : _) := by
    change cellEquiv _ _ (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension μ A hA f) = _
    rw [SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_restriction μ A hA F hs,
      LinearIsometryEquiv.apply_symm_apply]
  have hf : f ∈ SFLean.Full.Contrib.AMM.originalSymmetric (torusJob a L) :=
    (labelledEmbedding_physical_iff a L ha f).mp (he.symm ▸
      OPW009.torusSpace_subset_physical
        (PATH013.DomainMeasurableStatement_holds.1 _ _ _).1 g.property)
  exact ⟨⟨f, hf⟩, he⟩

def carrierEquiv (a : Application) (L : Length) (ha : (torusJob a L).Valid) :
    Original (torusJob a L) ≃ₗᵢ[ℂ] SFLean.Full.Operators.torusSpace a.q.N
      L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (carrierEmbedding a L ha).toLinearMap.codRestrict _
        (carrierEmbedding_mem a L ha)
      norm_map' := fun f => (carrierEmbedding a L ha).norm_map f }
    (fun g => by
      obtain ⟨f, hf⟩ := carrierEmbedding_surjective a L ha g
      exact ⟨f, Subtype.ext hf⟩)

end SFLean.Full.W.CMM06.Torus

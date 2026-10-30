module

public import SFLean.W.CMM06.Base
public import SFLean.W.CMM06.ContainerChart

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06.Container
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def labelledEmbedding (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) :
    OriginalLabelled (containerJob a U).geometry →ₗᵢ[ℂ]
      SFLean.Full.Operators.ContainerL2 a.q.N :=
  (cellEquiv a.q.N).toLinearIsometry.comp
    (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtensionIsometry
      (configurationLebesgue a.q.N)
      (originalAllowed (containerJob a U).geometry) (AMM17.geometry_colorBounds _ ha).2.2.2.2.1)

def carrierEmbedding (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) :
    Original (containerJob a U) →ₗᵢ[ℂ]
      SFLean.Full.Operators.ContainerL2 a.q.N :=
  (labelledEmbedding a U ha).comp (originalInclusion (containerJob a U))

theorem labelledEmbedding_project (a : Application) (U : Set R3) (ha : (containerJob a U).Valid)
    (f : OriginalLabelled (containerJob a U).geometry) :
    (fun X => labelledEmbedding a U ha f
      (F2OP008.assembleConfiguration X))
      =ᵐ[(containerJob a U).law] f := by
  apply (cellEquiv_project _ _).restrict.trans
  exact (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_coe _ _
    (AMM17.geometry_colorBounds _ ha).2.2.2.2.1 f).restrict.trans
      (indicator_ae_eq_restrict (AMM17.geometry_colorBounds _ ha).2.2.2.2.1)

theorem labelledEmbedding_physical_iff (a : Application) (U : Set R3) (ha : (containerJob a U).Valid)
    (f : OriginalLabelled (containerJob a U).geometry) :
    labelledEmbedding a U ha f ∈ SFLean.Full.Operators.containerPhysical a.q.N U
      (SFLean.Full.Thermal.Slab.radius (containerJob a U).q) ↔
        f ∈ SFLean.Full.Contrib.AMM.originalSymmetric (containerJob a U) := by
  let μ := configurationLebesgue a.q.N
  let A := originalAllowed (containerJob a U).geometry
  have hA := (AMM17.geometry_colorBounds _ ha).2.2.2.2.1
  let z := SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension μ A hA f
  have hz := SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_supported μ A hA f
  have hperm := AMM17.geometry_permutationInvariant (containerJob a U)
  have hset (π : Equiv.Perm (Fin a.q.N)) (X : Start a.q.N) :
      (fun i => X (π i)) ∈ A ↔ X ∈ A := by
    exact SDX004.originalAllowed_reindex (containerJob a U).geometry π X
  rw [original_mem_iff (containerJob a U) ha]
  change cellEquiv _ z ∈ _ ↔ _
  rw [cellEquiv_physical]
  constructor
  · rintro ⟨_, hi⟩ π
    exact (SFLean.Full.Challenge.V2.L2Correspondence.invariance_iff μ A hA
      _ (hperm π) (hset π) f).mp (hi π)
  · intro hi
    exact ⟨hz, fun π =>
      (SFLean.Full.Challenge.V2.L2Correspondence.invariance_iff μ A hA
        _ (hperm π) (hset π) f).mpr (hi π)⟩

theorem carrierEmbedding_mem (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) (f : Original (containerJob a U)) :
    carrierEmbedding a U ha f ∈ SFLean.Full.Operators.containerSpace a.q.N U
      (SFLean.Full.Thermal.Slab.radius (containerJob a U).q) := by
  change carrierEmbedding a U ha f ∈
    (SFLean.Full.Operators.containerSpace a.q.N U
      (SFLean.Full.Thermal.Slab.radius (containerJob a U).q) :
        Set (SFLean.Full.Operators.ContainerL2 a.q.N))
  rw [OPW010.ContainerCarrierDensityStatement_holds _ _ _ ha.2.1.1.1]
  exact (labelledEmbedding_physical_iff a U ha _).mpr f.property

theorem carrierEmbedding_surjective (a : Application) (U : Set R3) (ha : (containerJob a U).Valid)
    (g : SFLean.Full.Operators.containerSpace a.q.N U
      (SFLean.Full.Thermal.Slab.radius (containerJob a U).q)) :
    ∃ f : Original (containerJob a U), carrierEmbedding a U ha f = g := by
  let μ := configurationLebesgue a.q.N
  let A := originalAllowed (containerJob a U).geometry
  have hA := (AMM17.geometry_colorBounds _ ha).2.2.2.2.1
  let F := (cellEquiv a.q.N).symm (g : _)
  have hp : cellEquiv a.q.N F ∈
      SFLean.Full.Operators.containerPhysical a.q.N U
        (SFLean.Full.Thermal.Slab.radius (containerJob a U).q) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact OPW010.carrier_subset_physical _ _ _ ha.2.1.1.1 g.property
  have hs := ((cellEquiv_physical _ _ _ F).mp hp).1
  let f := SFLean.Full.Challenge.V2.L2Correspondence.restriction μ A F
  have he : labelledEmbedding a U ha f = (g : _) := by
    change cellEquiv _ (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension μ A hA f) = _
    rw [SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_restriction μ A hA F hs,
      LinearIsometryEquiv.apply_symm_apply]
  have hf : f ∈ SFLean.Full.Contrib.AMM.originalSymmetric (containerJob a U) :=
    (labelledEmbedding_physical_iff a U ha f).mp (he.symm ▸
      OPW010.carrier_subset_physical _ _ _ ha.2.1.1.1 g.property)
  exact ⟨⟨f, hf⟩, he⟩

def carrierEquiv (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) :
    Original (containerJob a U) ≃ₗᵢ[ℂ] SFLean.Full.Operators.containerSpace a.q.N U
      (SFLean.Full.Thermal.Slab.radius (containerJob a U).q) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (carrierEmbedding a U ha).toLinearMap.codRestrict _
        (carrierEmbedding_mem a U ha)
      norm_map' := fun f => (carrierEmbedding a U ha).norm_map f }
    (fun g => by
      obtain ⟨f, hf⟩ := carrierEmbedding_surjective a U ha g
      exact ⟨f, Subtype.ext hf⟩)

end SFLean.Full.W.CMM06.Container

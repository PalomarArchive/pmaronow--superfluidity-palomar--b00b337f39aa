module

public import SFLean.W.DEDUP202.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.DEDUP202
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

theorem original_mem_iff (a : Application) (ha : a.Valid)
    (f : OriginalLabelled a.pathJob.geometry) :
    f ∈ originalSymmetric a.pathJob ↔
      ∀ π : Equiv.Perm (Fin a.q.N), ∀ᵐ X ∂a.pathJob.law,
        f (fun i => X (π i)) = f X := by
  rw [AMM17.originalSymmetric_eq _ (AMM17.geometry_colorBounds _ ha.2.2)
    (AMM17.geometry_permutationInvariant _)]
  exact (AMM17.average_fixed_iff _ (SDX004.originalAction_mul _ _ _) f).trans
    (AMM17.original_invariant_iff _ _ _ f).symm

def labelledEmbedding (a : Application) (ha : a.Valid) :
    OriginalLabelled a.pathJob.geometry →ₗᵢ[ℂ]
      SFLean.Full.Operators.TorusL2 a.q.N (SFLean.Full.Contrib.SUPT.length a.q) :=
  (cellEquiv a.q.N (SFLean.Full.Contrib.SUPT.length a.q)).toLinearIsometry.comp
    (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtensionIsometry
      (startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q))
      (originalAllowed a.pathJob.geometry) (AMM17.geometry_colorBounds _ ha.2.2).2.2.2.2.1)

def carrierEmbedding (a : Application) (ha : a.Valid) :
    Original a →ₗᵢ[ℂ]
      SFLean.Full.Operators.TorusL2 a.q.N (SFLean.Full.Contrib.SUPT.length a.q) :=
  (labelledEmbedding a ha).comp (originalInclusion a)

theorem labelledEmbedding_project (a : Application) (ha : a.Valid)
    (f : OriginalLabelled a.pathJob.geometry) :
    (fun X => labelledEmbedding a ha f
      (projectConfiguration a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X))
      =ᵐ[a.pathJob.law] f := by
  apply (cellEquiv_project _ _ _).restrict.trans
  exact (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_coe _ _
    (AMM17.geometry_colorBounds _ ha.2.2).2.2.2.2.1 f).restrict.trans
      (indicator_ae_eq_restrict (AMM17.geometry_colorBounds _ ha.2.2).2.2.2.2.1)

theorem labelledEmbedding_physical_iff (a : Application) (ha : a.Valid)
    (f : OriginalLabelled a.pathJob.geometry) :
    labelledEmbedding a ha f ∈ SFLean.Full.Operators.torusPhysical a.q.N
      (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) ↔
        f ∈ originalSymmetric a.pathJob := by
  let μ := startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
  let A := originalAllowed a.pathJob.geometry
  have hA := (AMM17.geometry_colorBounds _ ha.2.2).2.2.2.2.1
  let z := SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension μ A hA f
  have hz := SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_supported μ A hA f
  have hperm := AMM17.geometry_permutationInvariant a.pathJob
  have hset (π : Equiv.Perm (Fin a.q.N)) (X : Start a.q.N) :
      (fun i => X (π i)) ∈ A ↔ X ∈ A := by
    exact SDX004.originalAllowed_reindex a.pathJob.geometry π X
  rw [original_mem_iff a ha]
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

theorem carrierEmbedding_mem (a : Application) (ha : a.Valid) (f : Original a) :
    carrierEmbedding a ha f ∈ SFLean.Full.Operators.torusSpace a.q.N
      (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) := by
  change carrierEmbedding a ha f ∈
    (SFLean.Full.Operators.torusSpace a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) :
        Set (SFLean.Full.Operators.TorusL2 a.q.N (SFLean.Full.Contrib.SUPT.length a.q)))
  rw [OPW009.TorusCarrierDensityStatement_holds _ _ _
    (PATH013.DomainMeasurableStatement_holds.1 _ _ _).1]
  exact (labelledEmbedding_physical_iff a ha _).mpr f.property

theorem carrierEmbedding_surjective (a : Application) (ha : a.Valid)
    (g : SFLean.Full.Operators.torusSpace a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))) :
    ∃ f : Original a, carrierEmbedding a ha f = g := by
  let μ := startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
  let A := originalAllowed a.pathJob.geometry
  have hA := (AMM17.geometry_colorBounds _ ha.2.2).2.2.2.2.1
  let F := (cellEquiv a.q.N (SFLean.Full.Contrib.SUPT.length a.q)).symm (g : _)
  have hp : cellEquiv a.q.N (SFLean.Full.Contrib.SUPT.length a.q) F ∈
      SFLean.Full.Operators.torusPhysical a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
        (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact OPW009.torusSpace_subset_physical
      (PATH013.DomainMeasurableStatement_holds.1 _ _ _).1 g.property
  have hs := ((cellEquiv_physical _ _ _ F).mp hp).1
  let f := SFLean.Full.Challenge.V2.L2Correspondence.restriction μ A F
  have he : labelledEmbedding a ha f = (g : _) := by
    change cellEquiv _ _ (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension μ A hA f) = _
    rw [SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_restriction μ A hA F hs,
      LinearIsometryEquiv.apply_symm_apply]
  have hf : f ∈ originalSymmetric a.pathJob :=
    (labelledEmbedding_physical_iff a ha f).mp (he.symm ▸
      OPW009.torusSpace_subset_physical
        (PATH013.DomainMeasurableStatement_holds.1 _ _ _).1 g.property)
  exact ⟨⟨f, hf⟩, he⟩

def carrierEquiv (a : Application) (ha : a.Valid) :
    Original a ≃ₗᵢ[ℂ] SFLean.Full.Operators.torusSpace a.q.N
      (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (carrierEmbedding a ha).toLinearMap.codRestrict _
        (carrierEmbedding_mem a ha)
      norm_map' := fun f => (carrierEmbedding a ha).norm_map f }
    (fun g => by
      obtain ⟨f, hf⟩ := carrierEmbedding_surjective a ha g
      exact ⟨f, Subtype.ext hf⟩)

end SFLean.Full.W.DEDUP202

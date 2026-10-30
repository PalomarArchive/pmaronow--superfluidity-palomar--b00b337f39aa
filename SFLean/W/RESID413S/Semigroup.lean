module

public import SFLean.W.RESID320.Spectral
public import SFLean.W.HFKA06.EnergyLimit
public import SFLean.Full.Contrib.RESID301.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID413S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (physicalSpace scalar)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320
open SFLean.Full.W.HFKA06
open OAI.HardSphere (regularHeat regularHeat_zero regularHeat_add regularHeat_apply_contract)

def localEmbedding (g : Geometry) (O : Set Point) :
    localHilbertForm g O →L[ℂ]
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction 1) => Scalar g 1) none).comp
    (localHilbertForm g O).subtypeL).codRestrict _ (by
      intro u
      apply Submodule.le_topologicalClosure
      exact Submodule.subset_span ⟨u, u.property, rfl⟩)

theorem localEmbedding_norm_le (g : Geometry) (O : Set Point) :
    ‖localEmbedding g O‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(u : HilbertJet g 1).ofLp none‖ ≤ 1 * ‖(u : HilbertJet g 1)‖
  simpa only [one_mul] using PiLp.norm_apply_le (u : HilbertJet g 1) none

theorem localEmbedding_range (g : Geometry) (O : Set Point)
    (f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) :
    (∃ u : localHilbertForm g O, localEmbedding g O u = f) ↔
      ∃ u ∈ (localHilbertForm g O : Set (HilbertJet g 1)),
        scalar u = (f : Scalar g 1) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.property, rfl⟩
  · rintro ⟨u, hu, hf⟩
    exact ⟨⟨u, hu⟩, Subtype.ext hf⟩

theorem localEmbedding_dense (g : Geometry) (O : Set Point) :
    DenseRange (localEmbedding g O) := by
  let D : Set (HilbertJet g 1) := localHilbertForm g O
  let J := localEmbedding g O
  have hr : Subtype.val '' range J = scalar '' D := by
    ext x
    constructor
    · rintro ⟨f, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨J ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  have hs : scalar '' D =
      ((localHilbertForm g O).map (PiLp.proj (𝕜 := ℂ) 2
        (fun _ : Option (Direction 1) => Scalar g 1) none).toLinearMap :
          Set (Scalar g 1)) := rfl
  have hspan : (Submodule.span ℂ (scalar '' D) : Set (Scalar g 1)) = scalar '' D := by
    rw [hs, Submodule.span_eq]
  apply Subtype.dense_iff.mpr
  intro x hx
  change x ∈ closure (Submodule.span ℂ (scalar '' D) : Set (Scalar g 1)) at hx
  rw [hspan] at hx
  exact (congrArg (fun S : Set (Scalar g 1) => x ∈ closure S) hr).mpr hx

theorem localEmbedding_injective (g : Geometry) (O : Set Point) :
    Function.Injective (localEmbedding g O) := by
  intro u v huv
  apply Subtype.ext
  apply (jetEquiv g 1).injective
  apply SFLean.Full.W.THX001.form_scalar_injOn g 0 1 O true u.property v.property
  exact congrArg Subtype.val huv

def localResolvent (g : Geometry) (O : Set Point) :
    physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) →L[ℂ]
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) :=
  letI := (localHilbertForm_closed g O).completeSpace_coe
  (localEmbedding g O).comp (localEmbedding g O).adjoint

def localHeat (g : Geometry) (O : Set Point) (t : ℝ) :
    physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) →L[ℂ]
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) :=
  regularHeat (localResolvent g O) t

theorem localResolvent_positive (g : Geometry) (O : Set Point) :
    (localResolvent g O).IsPositive := by
  let := (localHilbertForm_closed g O).completeSpace_coe
  exact isPositive_self_comp_adjoint _

theorem localResolvent_norm_le (g : Geometry) (O : Set Point) :
    ‖localResolvent g O‖ ≤ 1 := by
  let := (localHilbertForm_closed g O).completeSpace_coe
  exact self_comp_adjoint_norm_le _ (localEmbedding_norm_le g O)

theorem localResolvent_dense (g : Geometry) (O : Set Point) :
    DenseRange (localResolvent g O) := by
  let := (localHilbertForm_closed g O).completeSpace_coe
  exact denseRange_self_comp_adjoint _ (localEmbedding_dense g O)

theorem localHeat_energy_family (g : Geometry) (O : Set Point) :
    SFLean.Full.Contrib.RESID301.FormEnergyFamily
      (localHilbertForm g O : Set (HilbertJet g 1))
      (fun u => kinetic (jetEquiv g 1 u)) (localHeat g O) 0 := by
  let := (localHilbertForm_closed g O).completeSpace_coe
  refine ⟨regularHeat_zero _, (fun s t hs ht => regularHeat_add _ hs ht), ?_,
    (fun t _ => regularHeat_selfAdjoint _ t), ?_, ?_, ?_⟩
  · intro f
    rcases subsingleton_or_nontrivial
        (physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) with h | h
    · have he : (fun t : ℝ => localHeat g O (max 0 t) f) = fun _ => f :=
        funext fun _ => Subsingleton.elim _ _
      rw [he]
      exact continuous_const
    · exact regularHeat_clamped_continuous (localResolvent_positive g O)
        (localResolvent_norm_le g O) (localResolvent_dense g O) f
  · intro t _ f
    simp only [zero_mul, Real.exp_zero, one_mul]
    rcases subsingleton_or_nontrivial
        (physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) with h | h
    · exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
    · exact regularHeat_apply_contract (localResolvent_positive g O)
        (localResolvent_norm_le g O) t f
  · intro f
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact (regularHeat_energy_criterion_all (localEmbedding g O)
      (localEmbedding_norm_le g O) (localEmbedding_dense g O) f).trans
        (localEmbedding_range g O f)
  · intro u hu f hf
    let v : localHilbertForm g O := ⟨u, hu⟩
    have hv : localEmbedding g O v = f := Subtype.ext hf
    have hh := regularHeat_energy_limit_all (localEmbedding g O)
      (localEmbedding_norm_le g O) (localEmbedding_dense g O)
      (localEmbedding_injective g O) v
    have he : ‖v‖^2 - ‖localEmbedding g O v‖^2 = kinetic (jetEquiv g 1 u) := by
      change ‖u‖^2 - ‖scalar u‖^2 = _
      rw [SFLean.Full.W.ARM03.hilbert_norm_sq]
      change ‖(jetEquiv g 1 u).1‖^2 + kinetic (jetEquiv g 1 u) -
        ‖(jetEquiv g 1 u).1‖^2 = _
      ring
    rw [he, hv] at hh
    exact hh

end SFLean.Full.W.RESID413S

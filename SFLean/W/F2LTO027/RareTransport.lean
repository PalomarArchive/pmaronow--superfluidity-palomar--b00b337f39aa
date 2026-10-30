module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem fraction_eq (c : Choices) (p : SlabParams)
    (h : choiceMatches c.toGroupChoice p) :
    qu p c.H = usefulFraction c.toThermalChoice := by
  simp only [qu, usefulFraction, SFLean.Skeleton.qu, h.1]

theorem threshold_eq (c : Choices) (p : SlabParams)
    (h : choiceMatches c.toGroupChoice p) :
    mstar p c.H = threshold c.toGroupChoice := by
  simp only [mstar, threshold, SFLean.Skeleton.mstar, fraction_eq c p h, h.2.2.1]

theorem inverse_image_subset_iff {C D : Type*} [DecidableEq C] [DecidableEq D]
    (e : C ≃ D) (F : Finset D) (V : Finset C) :
    F ⊆ V.image e ↔ F.image e.symm ⊆ V := by
  rw [Finset.image_subset_iff]
  constructor
  · intro h x hx
    obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp (h hx)
    simpa only [← hvx, Equiv.symm_apply_apply] using hv
  · intro h x hx
    exact Finset.mem_image.mpr ⟨e.symm x,h x hx,e.apply_symm_apply x⟩

set_option backward.isDefEq.respectTransparency false in
theorem rare_bounds_of_vulnerable_inclusion (c : Choices) (p : SlabParams)
    (hp : choiceMatches c.toGroupChoice p) (hv : VulnerableAtV2 p c.H c.p1)
    (A : SurgeryAdapter p) (ha : EncodingAgreementV2 c p A)
    (heq : ∀ᵐ z ∂markedSlab p, ∀ a ∈ Finset.Icc 1 p.m,
      (model A).vulnerable a (A.stateEquiv z) ⊆
        (vulnerableV2 p (mstar p c.H) a z).image A.cellEquiv) :
    (model A).H4 (groupBase c.toGroupChoice) ∧
      (model A).H4plus (crossBase c.toGroupChoice) := by
  rcases ha with ⟨hsm,hsi,_,_,_,_,_,_,_,_,_,hμ,_,_,_,hm,_⟩
  let e : Marked p ≃ᵐ (model A).X :=
    { A.stateEquiv with measurable_toFun := hsm, measurable_invFun := hsi }
  have hcard (F : Finset (model A).Cell) :
      (F.image A.cellEquiv.symm).card = F.card :=
    Finset.card_image_of_injective _ A.cellEquiv.symm.injective
  constructor
  · intro a ha F
    rw [hm] at ha
    have hs : {z | F ⊆ (model A).vulnerable a (A.stateEquiv z)} ≤ᵐ[markedSlab p]
        {z | F.image A.cellEquiv.symm ⊆ vulnerableV2 p (mstar p c.H) a z} := by
      filter_upwards [heq] with z hz
      intro hF
      exact (inverse_image_subset_iff A.cellEquiv F _).mp (hF.trans (hz a ha))
    rw [hμ]
    change (markedSlab p).map e _ ≤ _
    rw [e.map_apply]
    change (markedSlab p) {z | F ⊆ (model A).vulnerable a (A.stateEquiv z)} ≤ _
    apply (measure_mono_ae hs).trans
    simpa only [groupBase, ← fraction_eq c p hp, ← hp.2.2.1, hcard] using
      hv.1 a ha (F.image A.cellEquiv.symm)
  · intro a ha b hb hab F
    rw [hm] at ha hb
    have hs : {z | F ⊆ (model A).vulnerable a (A.stateEquiv z) ∪
          (model A).vulnerable b (A.stateEquiv z)} ≤ᵐ[markedSlab p]
        {z | F.image A.cellEquiv.symm ⊆ vulnerableV2 p (mstar p c.H) a z ∪
          vulnerableV2 p (mstar p c.H) b z} := by
      filter_upwards [heq] with z hz
      intro hF
      apply (inverse_image_subset_iff A.cellEquiv F _).mp
      rw [Finset.image_union]
      exact hF.trans (Finset.union_subset_union (hz a ha) (hz b hb))
    rw [hμ]
    change (markedSlab p).map e _ ≤ _
    rw [e.map_apply]
    change (markedSlab p) {z | F ⊆ (model A).vulnerable a (A.stateEquiv z) ∪
      (model A).vulnerable b (A.stateEquiv z)} ≤ _
    apply (measure_mono_ae hs).trans
    simpa only [crossBase, ← fraction_eq c p hp, ← hp.2.2.1, hcard] using
      hv.2 a ha b hb hab (F.image A.cellEquiv.symm)

end SFLean.Full.W.F2LTO027

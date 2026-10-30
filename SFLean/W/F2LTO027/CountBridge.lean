module

public import SFLean.W.F2LTO027.AllocationRows
public import SFLean.W.F2LTO027.RareTransport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

set_option backward.isDefEq.respectTransparency false in
theorem accessibleCount_le (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (hA : EncodingAgreementV2 c p A) (z : Marked p) (hz : selected p z)
    (he : (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z))
    (a : ℕ) (v : Cell p) (ha : 1 ≤ a) (hM : 0 < p.M) :
    accessibleCountV2 p z a v ≤
      SFLean.Surgery.count ((model A).rows ((model A).exposed (A.stateEquiv z))) a
        ((model A).decode (A.stateEquiv z)).matching (A.cellEquiv v) := by
  rcases hA with ⟨_,_,_,_,_,_,_,_,hMF,_,hdecode,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    htable,_,hcode⟩
  let E := (model A).exposed (A.stateEquiv z)
  let y := (model A).decode (A.stateEquiv z)
  rcases hMF with ⟨_,_,_,_,_,_,_,_,_,hMF⟩
  rcases hMF E with ⟨hri,_,hr,hs,hmeta,haccess,_,hmatch⟩
  have ht := htable (expose p z) ⟨z,hz,rfl⟩
  rw [← he] at ht
  rcases ht with ⟨hrows,hslots,hlocal⟩
  have hreal (i : Row p) (hi : i ∈ groupRows p z.2 a v)
      (hiacc : accessibleV2 p (expose p z) i (z.1.2.1.val i)) :
      ∃ r : (model A).I E, (model A).rowCode E r = i.val ∧
        ((model A).rows E).anch r = A.cellEquiv v ∧
        ((model A).rows E).grp r = a ∧ ((model A).rows E).A r (y.matching r) = true := by
    have hi' := groupRows_metadata p z hz a v ha hM hi
    have hir : i.val ∈ (model A).rowLabels E := by
      rw [hrows]
      exact Finset.mem_image.mpr ⟨i,hi'.1,rfl⟩
    rw [← hr] at hir
    obtain ⟨r,_,hrcode⟩ := Finset.mem_image.mp hir
    obtain ⟨hanchor,hgroup,hacc⟩ := hlocal i hi'.1
    have hmatchR := (hmatch y r).1
    change (model A).matchingCode ((model A).embed E y) ((model A).rowCode E r) =
      (model A).slotCode E (y.matching r) at hmatchR
    rw [hdecode (A.stateEquiv z),hrcode,(hcode z hz i).1] at hmatchR
    have hslotmem : (z.1.2.1.val i).val ∈ (model A).slotLabels E := by
      rw [hmatchR,← hs]
      exact Finset.mem_image.mpr ⟨y.matching r,Finset.mem_univ _,rfl⟩
    rw [hslots] at hslotmem
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hslotmem
    have hji' : j = z.1.2.1.val i := Fin.ext hji
    subst j
    refine ⟨r,hrcode,?_,?_,?_⟩
    · rw [(hmeta r).1,hrcode,hanchor,hi'.2.1]
    · rw [(hmeta r).2,hrcode,hgroup,hi'.2.2]
    · rw [(haccess r (y.matching r)).1,hrcode,← hmatchR,(hacc _ hj).1]
      exact decide_eq_true hiacc
  let U := (groupRows p z.2 a v).filter
    (fun i => accessibleV2 p (expose p z) i (z.1.2.1.val i))
  let T := Finset.univ.filter (fun r : (model A).I E =>
    ((model A).rows E).anch r = A.cellEquiv v ∧ ((model A).rows E).grp r = a ∧
      ((model A).rows E).A r (y.matching r) = true)
  change U.card ≤ T.card
  have hincl : U.image Fin.val ⊆ T.image ((model A).rowCode E) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hig,hia⟩ := Finset.mem_filter.mp hi
    obtain ⟨r,hrcode,hranch,hrgrp,hracc⟩ := hreal i hig hia
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hranch,hrgrp,hracc⟩,hrcode⟩
  have hcard := Finset.card_le_card hincl
  simpa only [Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_image_of_injective _ hri] using hcard

set_option backward.isDefEq.respectTransparency false in
theorem vulnerable_inclusion (c : Choices) (p : SlabParams)
    (hp : choiceMatches c.toGroupChoice p) (A : SurgeryAdapter p)
    (hA : EncodingAgreementV2 c p A) (z : Marked p) (hz : selected p z)
    (he : (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z))
    (a : ℕ) (ha : 1 ≤ a) (hM : 0 < p.M) :
    (model A).vulnerable a (A.stateEquiv z) ⊆
      (vulnerableV2 p (mstar p c.H) a z).image A.cellEquiv := by
  have hpar : ∀ E, ((model A).rows E).mstar = threshold c.toGroupChoice := by
    rcases hA with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hrows,_⟩
    exact fun E => (hrows E).2.2
  intro w hw
  refine Finset.mem_image.mpr ⟨A.cellEquiv.symm w,?_,A.cellEquiv.apply_symm_apply w⟩
  simp only [vulnerableV2,Finset.mem_filter,Finset.mem_univ,true_and]
  have hcnt := accessibleCount_le c p A hA z hz he a (A.cellEquiv.symm w) ha hM
  have hwcnt := (Finset.mem_filter.mp hw).2
  change SFLean.Surgery.count ((model A).rows ((model A).exposed (A.stateEquiv z))) a
      ((model A).decode (A.stateEquiv z)).matching w <
      ((model A).rows ((model A).exposed (A.stateEquiv z))).mstar + 2 at hwcnt
  rw [hpar,← threshold_eq c p hp] at hwcnt
  simp only [Equiv.apply_symm_apply] at hcnt
  exact lt_of_le_of_lt hcnt hwcnt

theorem rare_bounds_of_selected_ae (c : Choices) (p : SlabParams)
    (hp : ScaledInput c p) (hv : VulnerableAtV2 p c.H c.p1)
    (hselected : ∀ᵐ z ∂markedSlab p, selected p z)
    (A : SurgeryAdapter p) (hA : EncodingAgreementV2 c p A) :
    (model A).H4 (groupBase c.toGroupChoice) ∧
      (model A).H4plus (crossBase c.toGroupChoice) := by
  have hexp : ∀ᵐ z ∂markedSlab p,
      (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z) := by
    rcases hA with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩
    exact he
  have hM : 0 < p.M := by
    rcases hp.1 with ⟨_,_,_,_,_,_,_,_,_,hM⟩
    omega
  apply rare_bounds_of_vulnerable_inclusion c p hp.2.1 hv A hA
  filter_upwards [hselected,hexp] with z hz he
  intro a ha
  exact vulnerable_inclusion c p hp.2.1 A hA z hz he a (Finset.mem_Icc.mp ha).1 hM

end SFLean.Full.W.F2LTO027

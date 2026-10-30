module

public import SFLean.W.F2LTO026.Codes

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO026
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem crossed_concrete {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) (l : (model A).J (A.expEquiv E))
    (hx : SFLean.Surgery.crossed (model A).geom ((model A).rows (A.expEquiv E)) i l) :
    ∃ k : rows p E, ∃ j : slots p E,
      (anchor p E (rowEquiv h E hE i).val = anchor p E k.val ∨
        face p (anchor p E (rowEquiv h E hE i).val) (anchor p E k.val)) ∧
      accessibleV2 p E (rowEquiv h E hE i).val j.val ∧
      accessibleV2 p E k.val (slotEquiv h E hE l).val := by
  obtain ⟨k, j, hn, ha, ha'⟩ := hx
  refine ⟨rowEquiv h E hE k, slotEquiv h E hE j, ?_, ?_, ?_⟩
  · rw [row_anchor h E hE i, row_anchor h E hE k] at hn
    rcases hn with he | he
    · exact Or.inl (A.cellEquiv.injective he)
    · exact Or.inr ((encoding_geometry h _ _).2.mp he)
  · simpa only [row_access h E hE, decide_eq_true_eq] using ha
  · simpa only [row_access h E hE, decide_eq_true_eq] using ha'

theorem fiber_h1 {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    SFLean.Surgery.H1at (model A).geom ((model A).rows (A.expEquiv E))
      ((model A).fiber (A.expEquiv E)) (model A).cmp.Rint := by
  intro i k _ hfar
  rw [(encoding_scalars h).1, row_anchor h E hE i, row_anchor h E hE k,
    (encoding_geometry h _ _).1] at hfar
  apply Set.eq_univ_of_forall
  rintro ⟨ω, η⟩
  obtain ⟨ω, rfl⟩ := A.pathEquiv.surjective ω
  obtain ⟨η, rfl⟩ := A.pathEquiv.surjective η
  apply (row_checks h E hE i k ω η).2
  intro hnear
  omega

theorem row_mass {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) (j : (model A).J (A.expEquiv E)) :
    ((model A).fiber (A.expEquiv E)).K i j univ =
      rowKernel p E (rowEquiv h E hE i).val (slotEquiv h E hE j).val univ := by
  calc
    _ = ((rowKernel p E (rowEquiv h E hE i).val
        (slotEquiv h E hE j).val).map A.pathEquiv) univ :=
      congrArg (fun μ => μ univ) (row_kernel h E hE i j)
    _ = _ := by
      exact (Measure.map_apply h.2.2.2.2.1 MeasurableSet.univ).trans
        (congrArg (rowKernel p E (rowEquiv h E hE i).val (slotEquiv h E hE j).val)
          Set.preimage_univ)

theorem fiber_h2 (hm : MassBoundsStatementV2)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hs : standing p) (h : EncodingAgreementV2 c p A)
    (E : Exposed p) (hE : attained p E) (ht : ValidTables p E) :
    SFLean.Surgery.H2at (model A).geom ((model A).rows (A.expEquiv E))
      ((model A).fiber (A.expEquiv E)) (model A).cmp.zlo (model A).cmp.zhi := by
  intro i l hx
  obtain ⟨k, j, hn, ha, ha'⟩ := crossed_concrete h E hE i l hx
  have hb := hm p hs E ht
  have hlo := hb.2 _ (rowEquiv h E hE i).property k.val k.property hn
    j.val j.property _ (slotEquiv h E hE l).property ha ha'
  have hup := hb.1 _ (rowEquiv h E hE i).property _ (slotEquiv h E hE l).property
  rw [row_mass h E hE]
  have hz := (encoding_scalars h).2.2
  simpa only [← hz.1, ← hz.2.1, ENNReal.ofReal_coe_nnreal] using And.intro hlo hup

theorem fiber_h31 (hm : MassBoundsStatementV2)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hc : PreparedV2 c) (hp : ScaledInput c p) (h : EncodingAgreementV2 c p A)
    (E : Exposed p) (hE : attained p E) (ht : ValidTables p E) (hsep : separated p E) :
    SFLean.Surgery.H31at (model A).geom ((model A).rows (A.expEquiv E))
      ((model A).fiber (A.expEquiv E)) (model A).cmp.η1 := by
  intro τ i hx k hki ωk hωk
  have hmass := fiber_h2 hm hp.1 h E hE ht i (τ i) hx
  rw [row_permitted h E hE k (τ k)] at hωk
  obtain ⟨η, hη, rfl⟩ := hωk
  have hi := (rowEquiv h E hE i).property
  have hk := (rowEquiv h E hE k).property
  have hj := (slotEquiv h E hE (τ i)).property
  have hl := (slotEquiv h E hE (τ k)).property
  have hrows : (rowEquiv h E hE k).val ≠ (rowEquiv h E hE i).val :=
    fun he => hki ((rowEquiv h E hE).injective (Subtype.ext he))
  have hslots : (slotEquiv h E hE (τ k)).val ≠ (slotEquiv h E hE (τ i)).val :=
    fun he => hki (τ.injective ((slotEquiv h E hE).injective (Subtype.ext he)))
  have hlow : ENNReal.ofReal (zminus p) ≤
      rowKernel p E (rowEquiv h E hE i).val (slotEquiv h E hE (τ i)).val univ := by
    rw [row_mass h E hE] at hmass
    simpa only [← (encoding_scalars h).2.2.1, ENNReal.ofReal_coe_nnreal] using hmass.1
  have hopen := (hc.2.1.2.2 p hp.1 hp.2.1.1 hp.2.1.2.1).1
    E ht hsep _ hi _ hj hlow _ hk hrows _ hl hslots η hη
  rw [row_kernel h E hE]
  change ((rowKernel p E _ _).map (pathMeasurableEquiv h)) _ ≤
    ((model A).cmp.η1 : ℝ≥0∞) * ((rowKernel p E _ _).map (pathMeasurableEquiv h)) univ
  rw [(pathMeasurableEquiv h).map_apply, (pathMeasurableEquiv h).map_apply]
  simp only [Set.preimage_univ]
  have hevent :
      (pathMeasurableEquiv h) ⁻¹' {x | (x, A.pathEquiv η) ∉
        ((model A).fiber (A.expEquiv E)).ok i k} =
      {x | ¬ pass p E (rowEquiv h E hE i).val (rowEquiv h E hE k).val x η} := by
    ext x
    exact not_congr (row_checks h E hE i k x η)
  rw [hevent]
  simpa only [← (encoding_scalars h).2.2.2.2.1, ENNReal.ofReal_coe_nnreal] using hopen

def extendMatching {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) (i : Fin n) : Fin n :=
  if hi : i ∈ s then (e ⟨i, hi⟩).val else i

theorem extendMatching_apply {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) (i : s) :
    extendMatching e i.val = (e i).val := by
  simp [extendMatching, i.property]

theorem extendMatching_bijOn {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    Set.BijOn (extendMatching e) s t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change extendMatching e i ∈ t
    rw [extendMatching_apply e ⟨i, hi⟩]
    exact (e ⟨i, hi⟩).property
  · intro i hi j hj he
    rw [extendMatching_apply e ⟨i, hi⟩, extendMatching_apply e ⟨j, hj⟩] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · intro j hj
    refine ⟨(e.symm ⟨j, hj⟩).val, (e.symm ⟨j, hj⟩).property, ?_⟩
    simp only [extendMatching_apply, e.apply_symm_apply]

theorem fiber_h3 (hm : MassBoundsStatementV2)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hc : PreparedV2 c) (hp : ScaledInput c p) (h : EncodingAgreementV2 c p A)
    (E : Exposed p) (hE : attained p E) (ht : ValidTables p E) (hsep : separated p E) :
    SFLean.Surgery.H3at (model A).geom ((model A).rows (A.expEquiv E))
      ((model A).fiber (A.expEquiv E)) (model A).cmp.ηglob := by
  intro τ i hx T hi ω hω
  let e := rowEquiv h E hE
  let f := slotEquiv h E hE
  let σ := extendMatching ((e.symm.trans τ).trans f)
  have hσ (k : (model A).I (A.expEquiv E)) : σ (e k).val = (f (τ k)).val := by
    simpa only [Equiv.trans_apply, e.symm_apply_apply] using
      extendMatching_apply ((e.symm.trans τ).trans f) (e k)
  let F := T.image (fun k => (e k).val)
  have hF : F ⊆ rows p E \ {(e i).val} := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨(e j).property, ?_⟩
    simp only [Finset.mem_singleton]
    intro he
    exact hi ((e.injective (Subtype.ext he)) ▸ hj)
  let ω' : Row p → RowPath p := fun k =>
    if hk : k ∈ rows p E then A.pathEquiv.symm (ω (e.symm ⟨k, hk⟩))
      else ContinuousMap.const SFLean.Full.Defs.Paths.Time 0
  have hω' (k : (model A).I (A.expEquiv E)) :
      ω' (e k).val = A.pathEquiv.symm (ω k) := by
    simp only [ω', (e k).property, dite_true, e.symm_apply_apply]
  have hperm : ∀ k ∈ F, ω' k ∈ permitted p E k (σ k) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hjp := hω j hj
    rw [row_permitted h E hE j (τ j)] at hjp
    rw [hσ, hω']
    obtain ⟨η, hη, he⟩ := hjp
    simpa only [← he, A.pathEquiv.symm_apply_apply] using hη
  have hmass := (fiber_h2 hm hp.1 h E hE ht i (τ i) hx).1
  rw [row_mass h E hE] at hmass
  have hlow : ENNReal.ofReal (zminus p) ≤ rowKernel p E (e i).val (σ (e i).val) univ := by
    rw [hσ]
    simpa only [← (encoding_scalars h).2.2.1, ENNReal.ofReal_coe_nnreal] using hmass
  have hins := (hc.2.1.2.2 p hp.1 hp.2.1.1 hp.2.1.2.1).2 E ht hsep σ
    (extendMatching_bijOn _) (e i).val (e i).property hlow F hF ω' hperm
  rw [hσ] at hins
  let B : Set (RowPath p) := {η | ∀ k ∈ T,
    (A.pathEquiv η, ω k) ∈ ((model A).fiber (A.expEquiv E)).ok i k}
  have hprod (η : RowPath p) :
      (∏ k ∈ F, {η' | pass p E (e i).val k η' (ω' k)}.indicator (1 : RowPath p → ℝ≥0∞) η) =
      B.indicator 1 η := by
    have hiff : (∀ k ∈ F, pass p E (e i).val k η (ω' k)) ↔ η ∈ B := by
      constructor
      · intro hpass k hk
        have hpk := hpass (e k).val (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
        rw [hω'] at hpk
        have hg := (row_checks h E hE i k η (A.pathEquiv.symm (ω k))).2 hpk
        simpa only [A.pathEquiv.apply_symm_apply] using hg
      · intro hB k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        rw [hω']
        apply (row_checks h E hE i j η (A.pathEquiv.symm (ω j))).1
        simpa only [A.pathEquiv.apply_symm_apply] using hB j hj
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_setOf_eq,
      Finset.prod_boole, hiff]
  have hbound : ENNReal.ofReal (1-247^3*p.m*p.M*c.Ct*D p^(-1/4 : ℝ)) *
      rowKernel p E (e i).val (f (τ i)).val univ ≤
      rowKernel p E (e i).val (f (τ i)).val B := by
    apply hins.trans
    calc
      _ = ∫⁻ η, B.indicator 1 η ∂rowKernel p E (e i).val (f (τ i)).val :=
        lintegral_congr hprod
      _ ≤ _ := lintegral_indicator_one_le B
  have hcoef : ENNReal.ofReal (1-247^3*p.m*p.M*c.Ct*D p^(-1/4 : ℝ)) =
      ((1 - (model A).cmp.ηglob : ℝ≥0) : ℝ≥0∞) := by
    rw [← (encoding_scalars h).2.2.2.2.2]
    rfl
  rw [row_kernel h E hE]
  change ((1 - (model A).cmp.ηglob : ℝ≥0) : ℝ≥0∞) *
      ((rowKernel p E _ _).map (pathMeasurableEquiv h)) univ ≤
      ((rowKernel p E _ _).map (pathMeasurableEquiv h)) _
  rw [(pathMeasurableEquiv h).map_apply, (pathMeasurableEquiv h).map_apply]
  simp only [Set.preimage_univ]
  rw [← hcoef] at ⊢
  exact hbound

theorem fiber_hypotheses (hm : MassBoundsStatementV2) (htables : TableValidityStatement)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hc : PreparedV2 c) (hp : ScaledInput c p) (h : EncodingAgreementV2 c p A)
    (E : Exposed p) (hE : attained p E) :
    SFLean.Surgery.FiberHypotheses (model A).geom ((model A).rows (A.expEquiv E))
      ((model A).fiber (A.expEquiv E)) (model A).cmp := by
  obtain ⟨ht, hs⟩ := htables p hp.1 E hE
  exact ⟨fiber_h1 h E hE, fiber_h2 hm hp.1 h E hE ht,
    fiber_h3 hm hc hp h E hE ht hs, fiber_h31 hm hc hp h E hE ht hs⟩

end SFLean.Full.W.F2LTO026

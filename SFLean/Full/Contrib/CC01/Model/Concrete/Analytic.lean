module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Geometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def localRows (d : Context) (E : Exposed d.parameters) :
    SFLean.Surgery.RowData ↥(rowSet d.parameters E) ↥(slotSet d.parameters E)
      SFLean.Full.Routes.Vertex ℕ where
  anch i := routeCellEquiv (anchor d.parameters E i.val)
  grp i := groupIndex d.parameters E i.val
  A i j := decide (accessible d.parameters E i.val j.val)
  Λact := (active d.parameters).image routeCellEquiv
  mstar := badThreshold d.spatial d.choices.toGroupChoice
  M := d.choices.M

theorem target_of_face (v w : Cell)
    (h : SFLean.Full.Routes.face (routeCellEquiv v) (routeCellEquiv w)) : target v w := by
  change ∃ i, (v i-w i).natAbs = 1 ∧ ∀ j, j ≠ i → v j = w j at h
  obtain ⟨i,hi,hr⟩ := h
  rcases Int.natAbs_eq_iff.mp hi with hp | hm
  · refine Or.inr ⟨i, Or.inr ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [ite_true]
      omega
    · simp only [if_neg hj]
      rw [hr j hj]
      omega
  · refine Or.inr ⟨i, Or.inl ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [ite_true]
      omega
    · simp only [if_neg hj]
      rw [hr j hj]
      omega

theorem crossed_concrete (d : Context) (E : Exposed d.parameters)
    (i : ↥(rowSet d.parameters E)) (l : ↥(slotSet d.parameters E))
    (hx : SFLean.Surgery.crossed (SFLean.Full.Routes.surgeryGeom 0) (localRows d E) i l) :
    ∃ k : ↥(rowSet d.parameters E), ∃ j : ↥(slotSet d.parameters E),
      target (anchor d.parameters E i.val) (anchor d.parameters E k.val) ∧
      accessible d.parameters E i.val j.val ∧ accessible d.parameters E k.val l.val := by
  obtain ⟨k,j,hn,ha,hb⟩ := hx
  refine ⟨k,j,?_,of_decide_eq_true ha,of_decide_eq_true hb⟩
  rcases hn with hn | hn
  · exact Or.inl (routeCellEquiv.injective hn)
  · exact target_of_face _ _ hn

theorem crossed_mass_at (hLocal : Local.PackageStatement) (d : Context) (hs : standing d.parameters)
    (E : Exposed d.parameters) (hE : attained d.parameters E) :
    SFLean.Surgery.H2at (SFLean.Full.Routes.surgeryGeom 0) (localRows d E)
      (localFiber d.parameters E) (comparison d).zlo (comparison d).zhi := by
  have ht := SFLean.Full.W.LNX035.TablesStatement_holds d.parameters hs E hE
  have hm : Local.CrossedMassStatement := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact h
  have hb := hm d.parameters hs E ht.1
  intro i l hx
  obtain ⟨k,j,hn,ha,hb'⟩ := crossed_concrete d E i l hx
  have hi : i.val ∈ rows d.parameters E := (rowSet_attained _ _ hE) ▸ i.property
  have hk : k.val ∈ rows d.parameters E := (rowSet_attained _ _ hE) ▸ k.property
  have hj : j.val ∈ slots d.parameters E := (slotSet_attained _ _ hE) ▸ j.property
  have hl : l.val ∈ slots d.parameters E := (slotSet_attained _ _ hE) ▸ l.property
  exact ⟨hb.2 i.val hi k.val hk hn j.val hj l.val hl ha hb', hb.1 i.val hi l.val hl⟩

theorem opponent_at (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (E : Exposed d.parameters) (hE : attained d.parameters E) :
    SFLean.Surgery.H31at (SFLean.Full.Routes.surgeryGeom 0) (localRows d E)
      (localFiber d.parameters E) (comparison d).η1 := by
  let p := d.parameters
  have hs := d.standing hd
  have ht := SFLean.Full.W.LNX035.TablesStatement_holds p hs E hE
  have hD0 : d.choices.D0 ≤ D p := le_trans hd.1.1.2.1 hd.2.2.2.2.2.2.2.1
  have hopen := (hd.1.2.1.2.2 p hs rfl rfl hD0).1
  intro τ i hx k hki w hw
  have hmass := (crossed_mass_at hLocal d hs E hE i (τ i) hx).1
  have hi : i.val ∈ rows p E := (rowSet_attained _ _ hE) ▸ i.property
  have hk : k.val ∈ rows p E := (rowSet_attained _ _ hE) ▸ k.property
  have hj : (τ i).val ∈ slots p E := (slotSet_attained _ _ hE) ▸ (τ i).property
  have hl : (τ k).val ∈ slots p E := (slotSet_attained _ _ hE) ▸ (τ k).property
  have hrows : k.val ≠ i.val := fun hh => hki (Subtype.ext hh)
  have hslots : (τ k).val ≠ (τ i).val := fun hh => hki (τ.injective (Subtype.ext hh))
  exact hopen E ht.1 ht.2 i.val hi (τ i).val hj hmass k.val hk hrows
    (τ k).val hl hslots w hw

theorem seed_marginal (d : Context) (hs : standing d.parameters) :
    (seed d hs (stateEquiv d.parameters hs)).ν = exposedLaw d.parameters := by
  let p := d.parameters
  let e := stateEquiv p hs
  change ((markedSlab p).map e).map (fun q : Coordinates p => q.val.1) = exposedLaw p
  have hm : Measurable (fun q : Coordinates p => q.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  calc
    _ = (markedSlab p).map (fun z => (e z).val.1) :=
      Measure.map_map (μ := markedSlab p) (f := (e : Marked p → Coordinates p))
        (g := fun q : Coordinates p => q.val.1) hm e.measurable
    _ = _ := by
      apply Measure.map_congr
      filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected p hs.1.1] with z hz
      rw [stateEquiv_selected p hs z hz]
      rfl

theorem exposed_attained (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    ∀ᵐ E ∂exposedLaw d.parameters, attained d.parameters E := by
  filter_upwards [raw_carrier hLocal d.parameters (d.standing hd)
    hd.2.2.2.2.2.2.2.2.2.2] with E hE
  have hne : matchingRaw d.parameters E ≠ 0 := by
    intro hh
    have := hE.1
    simp only [Xi, hh, Measure.coe_zero, Pi.zero_apply, lt_self_iff_false] at this
  haveI : Filter.NeBot (ae (matchingRaw d.parameters E)) := ae_neBot.mpr hne
  exact hE.2.exists

def CrossedAt (d : Context) (B : Bundle d) : Prop :=
  ∀ᵐ E ∂(base d B.data).ν, SFLean.Surgery.H2at B.data.seed.geom
    (B.data.seed.rows E) (B.data.seed.fiber E) (comparison d).zlo (comparison d).zhi

def OpponentAt (d : Context) (B : Bundle d) : Prop :=
  ∀ᵐ E ∂(base d B.data).ν, SFLean.Surgery.H31at B.data.seed.geom
    (B.data.seed.rows E) (B.data.seed.fiber E) (comparison d).η1

theorem crossed_mass : SFLean.Full.Contrib.CC01.Model.CrossedMassStatement F := by
  intro hLocal d hd
  change CrossedAt d (bundle d)
  apply (congrArg (CrossedAt d) (bundle_ready d hd)).mpr
  have hh := (exposed_attained hLocal d hd).mono (fun E hE =>
    crossed_mass_at hLocal d (d.standing hd) E hE)
  have hν := seed_marginal d (d.standing hd)
  change ∀ᵐ E ∂(seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd))).ν,
    SFLean.Surgery.H2at (SFLean.Full.Routes.surgeryGeom 0) (localRows d E)
      (localFiber d.parameters E) (comparison d).zlo (comparison d).zhi
  rw [hν]
  exact hh

theorem opponent : OpponentStatement F := by
  intro hLocal d hd
  change OpponentAt d (bundle d)
  apply (congrArg (OpponentAt d) (bundle_ready d hd)).mpr
  have hh := (exposed_attained hLocal d hd).mono (fun E hE => opponent_at hLocal d hd E hE)
  have hν := seed_marginal d (d.standing hd)
  change ∀ᵐ E ∂(seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd))).ν,
    SFLean.Surgery.H31at (SFLean.Full.Routes.surgeryGeom 0) (localRows d E)
      (localFiber d.parameters E) (comparison d).η1
  rw [hν]
  exact hh

end SFLean.Full.Contrib.CC01.Model.Concrete

module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Selected
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def emptyExposure (p : Parameters) (c : Cuts p) : Exposed p :=
  (c, ((fun _ => false), ((fun _ => ⟨[]⟩), fun _ => Sum.inl ())))

theorem emptyExposure_rows (p : Parameters) (c : Cuts p) :
    rows p (emptyExposure p c) = ∅ := by
  ext i
  simp [rows, retained, emptyExposure]

theorem emptyExposure_slots (p : Parameters) (c : Cuts p) :
    slots p (emptyExposure p c) = Finset.univ := by
  simp [slots, emptyExposure]

theorem emptyExposure_unbalanced (p : Parameters) (hN : 0 < p.N) (c : Cuts p) :
    ¬ balanced p (emptyExposure p c) := by
  intro hb
  simp only [balanced, emptyExposure_rows, emptyExposure_slots, Finset.card_empty,
    Finset.card_univ, Fintype.card_fin] at hb
  omega

def reserve (p : Parameters) (c : Cuts p) : Coordinates p :=
  embedState p (emptyExposure p c)
    ⟨labelEquiv p (emptyExposure p c), fun _ => 0⟩

theorem reserve_not_range (p : Parameters) (hN : 0 < p.N) (c : Cuts p) :
    reserve p c ∉ Set.range (selectedMap p) := by
  rintro ⟨z, he⟩
  have he' : expose p z.val = emptyExposure p c :=
    congrArg (fun q : Coordinates p => q.val.1) he
  exact emptyExposure_unbalanced p hN c (he' ▸ balanced_expose p z.val)

theorem cuts_not_countable (p : Parameters) (hN : 0 < p.N) : ¬ Countable (Cuts p) := by
  intro hc
  letI := hc
  let f : ℝ → Cuts p := fun x => ((fun _ => WithLp.toLp 2 (fun _ : Fin 3 => x)), 0)
  have hf : Function.Injective f := by
    intro x y he
    exact congrArg (fun q : Cuts p => q.1 ⟨0, hN⟩ 0) he
  exact not_countable hf.countable

theorem complement_not_countable (p : Parameters) (hN : 0 < p.N) :
    ¬ Countable ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) := by
  intro hc
  letI := hc
  let f : Cuts p → ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) :=
    fun c => ⟨reserve p c, reserve_not_range p hN c⟩
  have hf : Function.Injective f := by
    intro c d he
    exact congrArg (fun q : ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) =>
      q.val.val.1.1) he
  exact cuts_not_countable p hN hf.countable

/-- Endpoint mismatch supplies a reserve even when there are no active cells. -/
def rawReserve (p : Parameters) (x : ℝ) : Marked p :=
  ((((fun _ => WithLp.toLp 2 (fun _ : Fin 3 => x)),
      (fun _ => WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)))),
      (⟨id, Function.bijective_id⟩, 0)), fun _ => ⟨[]⟩)

theorem rawReserve_not_selected (p : Parameters) (hN : 0 < p.N) (x : ℝ) :
    ¬ selected p (rawReserve p x) := by
  intro hz
  have he := congrArg (fun v : R3 => v 0) ((hz.2.1 ⟨0, hN⟩).2)
  change (0 : ℝ) = 1 at he
  norm_num at he

theorem rawComplement_not_countable (p : Parameters) (hN : 0 < p.N) :
    ¬ Countable ({z : Marked p | selected p z}ᶜ : Set (Marked p)) := by
  intro hc
  letI := hc
  let f : ℝ → ({z : Marked p | selected p z}ᶜ : Set (Marked p)) :=
    fun x => ⟨rawReserve p x, rawReserve_not_selected p hN x⟩
  have hf : Function.Injective f := by
    intro x y he
    exact congrArg (fun q : ({z : Marked p | selected p z}ᶜ : Set (Marked p)) =>
      q.val.1.1.1 ⟨0, hN⟩ 0) he
  exact not_countable hf.countable

theorem extension (p : Parameters) (hΩ : IsOpen p.Ω) (hN : 0 < p.N) :
    ∃ e : Marked p ≃ᵐ Coordinates p,
      ∀ z (hz : selected p z), e z = selectedMap p ⟨z, hz⟩ := by
  letI := marked_standardBorel p
  letI := coordinates_standardBorel p
  let s : Set (Marked p) := {z | selected p z}
  have hs : MeasurableSet s := SFLean.Full.W.LNX035.selected_borel p hΩ
  have hf := selectedMap_embedding p hΩ
  have ht := hf.measurableSet_range
  letI : StandardBorelSpace (sᶜ : Set (Marked p)) := hs.compl.standardBorel
  letI : StandardBorelSpace ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) :=
    ht.compl.standardBorel
  let ec := PolishSpace.measurableEquivOfNotCountable
    (rawComplement_not_countable p hN) (complement_not_countable p hN)
  let e := (MeasurableEquiv.sumCompl hs).symm.trans
    ((MeasurableEquiv.sumCongr hf.equivRange ec).trans (MeasurableEquiv.sumCompl ht))
  refine ⟨e, ?_⟩
  intro z hz
  have hss : (MeasurableEquiv.sumCompl hs).symm z = Sum.inl ⟨z, hz⟩ := by
    simp [MeasurableEquiv.sumCompl, Equiv.sumCompl, s, hz]
  change (MeasurableEquiv.sumCompl ht)
    ((MeasurableEquiv.sumCongr hf.equivRange ec) ((MeasurableEquiv.sumCompl hs).symm z)) = _
  rw [hss]
  exact congrArg Subtype.val (hf.equivRange_apply ⟨z, hz⟩)

def stateEquiv (p : Parameters) (hs : standing p) : Marked p ≃ᵐ Coordinates p :=
  (extension p hs.1.1 (by have := hs.2.2.1; omega)).choose

theorem stateEquiv_selected (p : Parameters) (hs : standing p)
    (z : Marked p) (hz : selected p z) :
    stateEquiv p hs z = selectedMap p ⟨z, hz⟩ :=
  (extension p hs.1.1 (by have := hs.2.2.1; omega)).choose_spec z hz

end SFLean.Full.Contrib.CC01.Model.Concrete

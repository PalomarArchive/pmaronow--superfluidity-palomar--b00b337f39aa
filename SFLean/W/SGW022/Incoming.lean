module

public import SFLean.Full.Surgery.KernelNodes

@[expose] public section

/-! Joint measurability of the finite incoming sum on original-label strata. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW022

/-- Paste measurable restrictions along countably many measurable code fibers. -/
theorem measurable_of_countable_cuts {A B T : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Countable T]
    (c : A → T) (f : A → B)
    (hc : ∀ t, MeasurableSet {x | c x = t})
    (hf : ∀ t, Measurable (fun x : {x // c x = t} => f x.1)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ t, Subtype.val ''
      ((fun x : {x // c x = t} => f x.1) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      exact ⟨c x, ⟨x, rfl⟩, hx, rfl⟩
    · rintro ⟨t, y, hy, rfl⟩
      exact hy
  rw [heq]
  exact MeasurableSet.iUnion fun t => (hc t).subtype_image (hf t hs)

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C]

open SFLean.Full.Surgery

variable (D : Family E C P G)

/-- Read the decoded state using the fixed row and slot types of its stratum. -/
def fixedState {ij : Finset ℕ × Finset ℕ} (x : D.State)
    (h : (D.rowLabels (D.exposed x), D.slotLabels (D.exposed x)) = ij) :
    SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P) :=
  Eq.mp (congrArg (fun ij : Finset ℕ × Finset ℕ =>
    SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P)) h) (D.decode x)

theorem fixedState_paths {ij : Finset ℕ × Finset ℕ} (x : D.State)
    (h : (D.rowLabels (D.exposed x), D.slotLabels (D.exposed x)) = ij) (i : ij.1) :
    D.pathCode x i = (fixedState D x h).paths i := by
  cases h
  simp [fixedState, Family.pathCode, i.2]

theorem fixedState_matching {ij : Finset ℕ × Finset ℕ} (x : D.State)
    (h : (D.rowLabels (D.exposed x), D.slotLabels (D.exposed x)) = ij) (i : ij.1) :
    D.matchingCode x i = ((fixedState D x h).matching i : ℕ) := by
  cases h
  simp [fixedState, Family.matchingCode, i.2]

theorem fixedState_matching_eq_iff {ij : Finset ℕ × Finset ℕ} (x : D.State)
    (h : (D.rowLabels (D.exposed x), D.slotLabels (D.exposed x)) = ij)
    (τ : ij.1 ≃ ij.2) :
    (fixedState D x h).matching = τ ↔
      ∀ i : ij.1, D.matchingCode x i = (τ i : ℕ) := by
  constructor
  · rintro rfl i
    exact fixedState_matching D x h i
  · intro hτ
    ext i
    exact (fixedState_matching D x h i).symm.trans (hτ i)

/-- The finite anchor, group, and accessibility tables form a countable code. -/
abbrev Tables (ij : Finset ℕ × Finset ℕ) (C : Type) :=
  (ij.1 → C) × (ij.1 → ℕ) × (ij.1 → ij.2 → Bool)

def tables (e : E) (ij : Finset ℕ × Finset ℕ) : Tables ij C :=
  (fun i => D.anchor e i, fun i => D.group e i, fun i j => D.access e i j)

def tableRows (ij : Finset ℕ × Finset ℕ) (t : Tables ij C) :
    SFLean.Surgery.RowData ij.1 ij.2 C ℕ where
  anch := t.1
  grp := t.2.1
  A := t.2.2
  Λact := D.active
  mstar := D.mst
  M := D.M

def incomingSum (ij : Finset ℕ × Finset ℕ) (e : E) (Γ : G) (a : ℕ)
    (y : SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P)) : ℝ≥0∞ :=
  ∑ u : SFLean.Surgery.LabeledRoute D.geom (tableRows D ij (tables D e ij)) a,
    SFLean.Surgery.incoming (tableRows D ij (tables D e ij)) (D.tableFiber e ij)
      D.router u Γ y.matching y.paths

theorem incomingSum_eq {ij : Finset ℕ × Finset ℕ} (x : D.State)
    (h : (D.rowLabels (D.exposed x), D.slotLabels (D.exposed x)) = ij) (Γ : G) (a : ℕ) :
    incomingSum D ij (D.exposed x) Γ a (fixedState D x h) =
      ∑ u : SFLean.Surgery.LabeledRoute D.geom (D.rows (D.exposed x)) a,
        SFLean.Surgery.incoming (D.rows (D.exposed x)) (D.fiber (D.exposed x))
          D.router u Γ (D.decode x).matching (D.decode x).paths := by
  cases h
  rfl

theorem measurable_tables_cut {A : Type*} [MeasurableSpace A]
    (hgrp : ∀ i, Measurable (fun e => D.group e i))
    (hanch : ∀ i v, MeasurableSet {e | D.anchor e i = v})
    (hacc : ∀ i j, Measurable (fun e => D.access e i j))
    {e : A → E} (he : Measurable e) (ij : Finset ℕ × Finset ℕ) (t : Tables ij C) :
    MeasurableSet {z | tables D (e z) ij = t} := by
  have h₁ : MeasurableSet {z | ∀ i : ij.1, D.anchor (e z) i = t.1 i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : ij.1 => (hanch i (t.1 i)).preimage he
  have h₂ : MeasurableSet {z | ∀ i : ij.1, D.group (e z) i = t.2.1 i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : ij.1 =>
      measurableSet_eq_fun ((hgrp i).comp he) (measurable_const (a := t.2.1 i))
  have h₃ : MeasurableSet {z | ∀ (i : ij.1) (j : ij.2),
      D.access (e z) i j = t.2.2 i j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : ij.1 => MeasurableSet.iInter fun j : ij.2 =>
      measurableSet_eq_fun ((hacc i j).comp he) (measurable_const (a := t.2.2 i j))
  convert h₁.inter (h₂.inter h₃) using 1
  rcases t with ⟨b, g, a⟩
  ext z
  simp only [tables, Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.mk.injEq,
    funext_iff]

/-- With row tables and matching fixed, each summand uses the prescribed normalizers. -/
theorem measurable_incoming_fixed (hr : D.RouteMeasurable)
    (ij : Finset ℕ × Finset ℕ)
    (hZ : ∀ (τ : ij.1 ≃ ij.2) (S : Finset ij.1),
      Measurable (fun z : D.Stratum ij × (ij.1 → (Unit ⊕ P)) =>
        (D.tableFiber z.1.1 ij).ZS τ S z.2))
    (R : SFLean.Surgery.RowData ij.1 ij.2 C ℕ) (a : ℕ) (τ : ij.1 ≃ ij.2) :
    Measurable (fun z : G × (D.Stratum ij × (ij.1 → (Unit ⊕ P))) =>
      ∑ u : SFLean.Surgery.LabeledRoute D.geom R a,
        SFLean.Surgery.incoming R (D.tableFiber z.2.1.1 ij) D.router u z.1 τ z.2.2) := by
  apply Finset.measurable_sum
  intro u hu
  unfold SFLean.Surgery.incoming SFLean.Surgery.Fiber.cDens
  have hrate : Measurable (fun Γ : G =>
      u.R D.router (SFLean.Surgery.ract τ u.perm⁻¹) Γ) := by
    exact Measurable.ite (hr _ _) measurable_const measurable_const
  exact ((hrate.comp measurable_fst).mul
    ((hZ (SFLean.Surgery.ract τ u.perm⁻¹) u.selected).comp measurable_snd)).div
    ((hZ τ u.selected).comp measurable_snd)

theorem measurable_incoming_stratum {A : Type*} [MeasurableSpace A] [Countable C]
    (hgrp : ∀ i, Measurable (fun e => D.group e i))
    (hanch : ∀ i v, MeasurableSet {e | D.anchor e i = v})
    (hacc : ∀ i j, Measurable (fun e => D.access e i j))
    (hr : D.RouteMeasurable) (ij : Finset ℕ × Finset ℕ)
    (hZ : ∀ (τ : ij.1 ≃ ij.2) (S : Finset ij.1),
      Measurable (fun z : D.Stratum ij × (ij.1 → (Unit ⊕ P)) =>
        (D.tableFiber z.1.1 ij).ZS τ S z.2))
    (e : A → D.Stratum ij) (he : Measurable e) (γ : A → G) (hγ : Measurable γ)
    (y : A → SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P))
    (hω : Measurable (fun x => (y x).paths))
    (hm : ∀ τ, MeasurableSet {x | (y x).matching = τ}) (a : ℕ) :
    Measurable (fun x => incomingSum D ij (e x).1 (γ x) a (y x)) := by
  apply measurable_of_countable_cuts (fun x => tables D (e x).1 ij)
  · exact measurable_tables_cut D hgrp hanch hacc (measurable_subtype_coe.comp he) ij
  · intro t
    let T := {x : A // tables D (e x).1 ij = t}
    apply measurable_of_countable_cuts (fun x : T => (y x.1).matching)
    · intro τ
      exact (hm τ).preimage measurable_subtype_coe
    · intro τ
      let U := {x : T // (y x.1).matching = τ}
      have hc : Measurable (fun x : U => x.1.1) :=
        measurable_subtype_coe.comp measurable_subtype_coe
      have hp : Measurable (fun x : U => (γ x.1.1, (e x.1.1, (y x.1.1).paths))) :=
        (hγ.comp hc).prodMk ((he.comp hc).prodMk (hω.comp hc))
      have hf := (measurable_incoming_fixed D hr ij hZ (tableRows D ij t) a τ).comp hp
      convert hf using 1
      funext x
      dsimp only [incomingSum, Function.comp_apply]
      rw [x.1.2, x.2]

variable [MeasurableSpace (Finset C)]

/-- The frozen incoming measurability contract, without additional premises. -/
theorem IncomingMeasurableStatement_holds :
    SFLean.Full.Surgery.Family.IncomingMeasurableStatement D := by
  intro hD hc hr hblock hmarg hprod hbound a
  have hZ := fun ij τ S => (hblock hD hmarg hprod hbound ij τ S).1
  obtain ⟨_, _, _, hC, _, _, _, hrows, hslots, hgrp, hanch, hacc, _⟩ := hD
  let : Countable C := hC
  have hex : Measurable (fun z : G × D.State => D.exposed z.2) :=
    hc.2.1.comp measurable_snd
  apply measurable_of_countable_cuts (fun z : G × D.State =>
    (D.rowLabels (D.exposed z.2), D.slotLabels (D.exposed z.2)))
  · intro ij
    exact ((hrows.comp hex).prodMk (hslots.comp hex)) (measurableSet_singleton ij)
  · intro ij
    let A := {z : G × D.State //
      (D.rowLabels (D.exposed z.2), D.slotLabels (D.exposed z.2)) = ij}
    let e : A → D.Stratum ij := fun z => ⟨D.exposed z.1.2, z.2⟩
    have he : Measurable e :=
      (hex.comp measurable_subtype_coe).subtype_mk
    have hx : Measurable (fun z : A => z.1.2) :=
      measurable_snd.comp measurable_subtype_coe
    let y : A → SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P) :=
      fun z => fixedState D z.1.2 z.2
    have hω : Measurable (fun z => (y z).paths) := by
      apply Measurable.of_eval
      intro i
      have hpath := (hc.2.2.2.2 i).comp hx
      convert hpath using 1
      funext z
      exact (fixedState_paths D z.1.2 z.2 i).symm
    have hτ : ∀ τ, MeasurableSet {z | (y z).matching = τ} := by
      intro τ
      have heq : {z | (y z).matching = τ} =
          {z | ∀ i : ij.1, D.matchingCode z.1.2 i = (τ i : ℕ)} := by
        ext z
        exact fixedState_matching_eq_iff D z.1.2 z.2 τ
      rw [heq]
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i : ij.1 =>
        measurableSet_eq_fun ((hc.2.2.2.1 i).comp hx) measurable_const
    have hf := measurable_incoming_stratum D hgrp hanch hacc hr ij (hZ ij)
      e he (fun z => z.1.1) (measurable_fst.comp measurable_subtype_coe) y hω hτ a
    convert hf using 1
    funext z
    exact (incomingSum_eq D z.1.2 z.2 z.1.1 a).symm

end SFLean.Full.W.SGW022

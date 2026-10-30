module

public import SFLean.W.CC01.Like.Normalizers
public import SFLean.W.SGW022.Incoming

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Like
open SFLean.Surgery SFLean.SkeletonB
open SFLean.Full.W.SGW022 (measurable_of_countable_cuts)

variable (S : SurgeryModel)

abbrev Tables (ij : Finset ℕ × Finset ℕ) (C : Type) :=
  (ij.1 → C) × (ij.1 → ℕ) × (ij.1 → ij.2 → Bool)

def tables (ij : Finset ℕ × Finset ℕ) (E : S.Exp) : Tables ij S.Cell :=
  (fun i => S.codedAnchor E i, fun i => S.codedGroup E i, fun i j => S.codedAccess E i j)

def tableRowsFrom (ij : Finset ℕ × Finset ℕ) (t : Tables ij S.Cell) :
    RowData ij.1 ij.2 S.Cell ℕ := ⟨t.1, t.2.1, t.2.2, S.active, S.mst, S.M⟩

theorem measurable_tables_cut {A : Type} [MeasurableSpace A]
    (hc : S.MeasurableFamilyLaws) {e : A → S.Exp} (he : Measurable e)
    (ij : Finset ℕ × Finset ℕ) (t : Tables ij S.Cell) :
    MeasurableSet {z | tables S ij (e z) = t} := by
  obtain ⟨_, _, hg, ha, hacc, _⟩ := hc
  have h₁ : MeasurableSet {z | ∀ i : ij.1, S.codedAnchor (e z) i = t.1 i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (ha i (t.1 i)).preimage he
  have h₂ : MeasurableSet {z | ∀ i : ij.1, S.codedGroup (e z) i = t.2.1 i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun ((hg i).comp he) measurable_const
  have h₃ : MeasurableSet {z | ∀ (i : ij.1) (j : ij.2),
      S.codedAccess (e z) i j = t.2.2 i j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((hacc i j).comp he) measurable_const
  convert h₁.inter (h₂.inter h₃) using 1
  rcases t with ⟨b, g, a⟩
  ext z
  simp only [tables, Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.mk.injEq, funext_iff]

theorem measurable_fixed_likelihood
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ})
    (hS : S.MatchingLaws) (ij : Finset ℕ × Finset ℕ)
    (R : RowData ij.1 ij.2 S.Cell ℕ) (a : ℕ) (τ : ij.1 ≃ ij.2) :
    Measurable (fun z : S.Skel × (Stratum S ij × (ij.1 → S.Path)) =>
      likelihoodENN S.geom R (tableFiber S ij z.2.1.1) S.router a z.1 τ z.2.2) := by
  have hout : Measurable (fun Γ : S.Skel =>
      ∑ u : LabeledRoute S.geom R a, u.R S.router τ Γ) := by
    apply Finset.measurable_sum
    intro u _
    exact Measurable.ite (hr _ _) measurable_const measurable_const
  have hin : Measurable (fun z : S.Skel × (Stratum S ij × (ij.1 → S.Path)) =>
      ∑ u : LabeledRoute S.geom R a,
        incoming R (tableFiber S ij z.2.1.1) S.router u z.1 τ z.2.2) := by
    apply Finset.measurable_sum
    intro u _
    unfold incoming Fiber.cDens
    have hrate : Measurable (fun Γ : S.Skel =>
        u.R S.router (ract τ u.perm⁻¹) Γ) :=
      Measurable.ite (hr _ _) measurable_const measurable_const
    exact ((hrate.comp measurable_fst).mul
      ((measurable_tableZS S hS ij (ract τ u.perm⁻¹) u.selected).comp measurable_snd)).div
      ((measurable_tableZS S hS ij τ u.selected).comp measurable_snd)
  exact (measurable_const.sub (hout.comp measurable_fst)).add hin

theorem measurable_stratum_likelihood {A : Type} [MeasurableSpace A]
    (hS : S.MatchingLaws)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ})
    (ij : Finset ℕ × Finset ℕ) (e : A → Stratum S ij) (he : Measurable e)
    (γ : A → S.Skel) (hγ : Measurable γ)
    (y : A → State ij.1 ij.2 S.Path) (hω : Measurable (fun x => (y x).paths))
    (hm : ∀ τ, MeasurableSet {x | (y x).matching = τ}) (a : ℕ) :
    Measurable (fun x => likelihoodENN S.geom (tableRows S ij (e x).1)
      (tableFiber S ij (e x).1) S.router a (γ x) (y x).matching (y x).paths) := by
  let : Countable S.Cell := hS.2.1
  apply measurable_of_countable_cuts (fun x => tables S ij (e x).1)
  · exact measurable_tables_cut S hS.1 (measurable_subtype_coe.comp he) ij
  · intro t
    let T := {x : A // tables S ij (e x).1 = t}
    apply measurable_of_countable_cuts (fun x : T => (y x.1).matching)
    · intro τ
      exact (hm τ).preimage measurable_subtype_coe
    · intro τ
      let U := {x : T // (y x.1).matching = τ}
      have hc : Measurable (fun x : U => x.1.1) :=
        measurable_subtype_coe.comp measurable_subtype_coe
      have hp : Measurable (fun x : U => (γ x.1.1, (e x.1.1, (y x.1.1).paths))) :=
        (hγ.comp hc).prodMk ((he.comp hc).prodMk (hω.comp hc))
      have hf := (measurable_fixed_likelihood S hr hS ij (tableRowsFrom S ij t) a τ).comp hp
      convert hf using 1
      funext x
      change likelihoodENN S.geom (tableRowsFrom S ij (tables S ij (e x.1.1).1))
        (tableFiber S ij (e x.1.1).1) S.router a (γ x.1.1)
        (y x.1.1).matching (y x.1.1).paths = _
      rw [x.1.2, x.2]
      rfl

end SFLean.Full.W.CC01.Like

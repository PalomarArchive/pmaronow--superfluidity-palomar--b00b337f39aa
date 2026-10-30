module

public import SFLean.W.LNX050.Coded
public import SFLean.W.SGW001.FiniteProduct
public import SFLean.W.SGW005.Normalize
public import SFLean.W.SGW020.ParametricMarginal
public import SFLean.W.SGW022.Incoming

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LNX050
open SFLean.Surgery SFLean.SkeletonB
open SFLean.Full.W.SGW022 (measurable_of_countable_cuts)

variable (S : SurgeryModel)

theorem codedPhi_measurable (h : S.MeasurableFamilyLaws)
    (ij : Finset ℕ × Finset ℕ) (s : Finset ij.1) :
    Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
      (codedFiber S z.1.1 ij).Φ s z.2) := by
  have hcheck := h.2.2.2.2.2.2.1
  have he : {z : LabelStratum S ij × (ij.1 → S.Path) |
      z.2 ∈ (codedFiber S z.1.1 ij).passSet s} =
      ⋂ i ∈ s, ⋂ k, ⋂ (_ : k ≠ i),
        {z | (z.2 i, z.2 k) ∈ S.codedCheck z.1.1 i k} := by
    ext z
    simp [Fiber.passSet, codedFiber]
  change Measurable ({z : LabelStratum S ij × (ij.1 → S.Path) |
    z.2 ∈ (codedFiber S z.1.1 ij).passSet s}.indicator (fun _ => (1 : ℝ≥0∞)))
  apply measurable_const.indicator
  rw [he]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact (show Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
      (z.1.1,(z.2 i,z.2 k))) from
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply k).comp measurable_snd))) (hcheck i k)

theorem codedZS_measurable (hM : S.MatchingLaws) (ij : Finset ℕ × Finset ℕ)
    (τ : ij.1 ≃ ij.2) (s : Finset ij.1) :
    Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
      (codedFiber S z.1.1 ij).ZS τ s z.2) := by
  let K : ij.1 → Kernel (LabelStratum S ij) S.Path := fun i =>
    S.codedKernel.comap (fun e => ((e.1,i),τ i))
      ((measurable_subtype_coe.prodMk measurable_const).prodMk measurable_const)
  have hK : ∀ i e, K i e Set.univ ≠ ⊤ := by
    intro i e
    letI := codedKernel_finite S hM ij e i (τ i)
    change S.codedKernel ((e.1,i),τ i) Set.univ ≠ ⊤
    exact measure_ne_top _ _
  exact SFLean.Full.W.SGW020.ParametricMarginalStatement_holds
    SFLean.Full.W.SGW001.FiniteProductStatement_holds
    SFLean.Full.W.SGW005.BoundedNormalizeStatement_holds
    K hK s _ (codedPhi_measurable S hM.1 ij s)

abbrev CodedTables (ij : Finset ℕ × Finset ℕ) (C : Type) :=
  (ij.1 → C) × (ij.1 → ℕ) × (ij.1 → ij.2 → Bool)

def codedTables (e : S.Exp) (ij : Finset ℕ × Finset ℕ) : CodedTables ij S.Cell :=
  (fun i => S.codedAnchor e i, fun i => S.codedGroup e i,
    fun i j => S.codedAccess e i j)

def tableRows (ij : Finset ℕ × Finset ℕ) (t : CodedTables ij S.Cell) :
    RowData ij.1 ij.2 S.Cell ℕ := ⟨t.1,t.2.1,t.2.2,S.active,S.mst,S.M⟩

theorem codedTables_measurable_cut {A : Type} [MeasurableSpace A]
    (h : S.MeasurableFamilyLaws) (e : A → S.Exp) (he : Measurable e)
    (ij : Finset ℕ × Finset ℕ) (t : CodedTables ij S.Cell) :
    MeasurableSet {z | codedTables S (e z) ij = t} := by
  have hg := h.2.2.1
  have ha := h.2.2.2.1
  have hA := h.2.2.2.2.1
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
      measurableSet_eq_fun ((hA i j).comp he) measurable_const
  convert h₁.inter (h₂.inter h₃) using 1
  rcases t with ⟨b,g,a⟩
  ext z
  simp only [codedTables, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Prod.mk.injEq, funext_iff]

theorem likelihood_fixed_measurable (hM : S.MatchingLaws)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ})
    (ij : Finset ℕ × Finset ℕ) (R : RowData ij.1 ij.2 S.Cell ℕ)
    (a : ℕ) (τ : ij.1 ≃ ij.2) :
    Measurable (fun z : S.Skel × (LabelStratum S ij × (ij.1 → S.Path)) =>
      likelihoodENN S.geom R (codedFiber S z.2.1.1 ij) S.router a z.1 τ z.2.2) := by
  have hrate (u : LabeledRoute S.geom R a) (σ : ij.1 ≃ ij.2) :
      Measurable (fun Γ => u.R S.router σ Γ) :=
    Measurable.ite (hr _ _) measurable_const measurable_const
  apply Measurable.add
  · exact measurable_const.sub (Finset.measurable_sum _ fun u _ =>
      (hrate u τ).comp measurable_fst)
  · apply Finset.measurable_sum
    intro u _
    unfold incoming Fiber.cDens
    exact ((hrate u (ract τ u.perm⁻¹)).comp measurable_fst).mul
      ((codedZS_measurable S hM ij (ract τ u.perm⁻¹) u.selected).comp measurable_snd)
      |>.div ((codedZS_measurable S hM ij τ u.selected).comp measurable_snd)

theorem codedLikelihood_measurable {A : Type} [MeasurableSpace A] [Countable S.Cell]
    (hM : S.MatchingLaws)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ})
    (ij : Finset ℕ × Finset ℕ) (e : A → LabelStratum S ij) (he : Measurable e)
    (γ : A → S.Skel) (hγ : Measurable γ) (y : A → State ij.1 ij.2 S.Path)
    (hω : Measurable (fun z => (y z).paths))
    (hτ : ∀ τ, MeasurableSet {z | (y z).matching = τ}) (a : ℕ) :
    Measurable (fun z => likelihoodENN S.geom (codedRows S (e z).1 ij)
      (codedFiber S (e z).1 ij) S.router a (γ z) (y z).matching (y z).paths) := by
  apply measurable_of_countable_cuts (fun z => codedTables S (e z).1 ij)
  · exact codedTables_measurable_cut S hM.1 _ (measurable_subtype_coe.comp he) ij
  · intro t
    let T := {z : A // codedTables S (e z).1 ij = t}
    apply measurable_of_countable_cuts (fun z : T => (y z.1).matching)
    · intro τ
      exact (hτ τ).preimage measurable_subtype_coe
    · intro τ
      let U := {z : T // (y z.1).matching = τ}
      have hc : Measurable (fun z : U => z.1.1) :=
        measurable_subtype_coe.comp measurable_subtype_coe
      have hp : Measurable (fun z : U => (γ z.1.1, (e z.1.1, (y z.1.1).paths))) :=
        (hγ.comp hc).prodMk ((he.comp hc).prodMk (hω.comp hc))
      have hf := (likelihood_fixed_measurable S hM hr ij (tableRows S ij t) a τ).comp hp
      convert hf using 1
      funext z
      change likelihoodENN S.geom (tableRows S ij (codedTables S (e z.1.1).1 ij))
        _ _ _ _ _ _ = _
      rw [z.1.2, z.2]
      rfl

theorem rawLikelihood_measurable (hM : S.MatchingLaws) (hcon : S.ConstructionLaws)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ}) (a : ℕ) :
    Measurable (fun z : S.Skel × S.X =>
      likelihoodENN S.geom (S.rows (S.exposed z.2)) (S.fiber (S.exposed z.2))
        S.router a z.1 (S.decode z.2).matching (S.decode z.2).paths) := by
  have hC := hM.2.1
  letI := hC
  have hex := hM.2.2.2.2.2.2.2.1
  have hz : Measurable (fun z : S.Skel × S.X => S.exposed z.2) :=
    hex.comp measurable_snd
  apply measurable_of_countable_cuts (fun z : S.Skel × S.X =>
    (S.rowLabels (S.exposed z.2), S.slotLabels (S.exposed z.2)))
  · intro ij
    exact ((hM.1.1.comp hz).prodMk (hM.1.2.1.comp hz)) (measurableSet_singleton ij)
  · intro ij
    let A := {z : S.Skel × S.X //
      (S.rowLabels (S.exposed z.2), S.slotLabels (S.exposed z.2)) = ij}
    let e : A → LabelStratum S ij := fun z => ⟨S.exposed z.1.2,z.2⟩
    have he : Measurable e := (hz.comp measurable_subtype_coe).subtype_mk
    have hx : Measurable (fun z : A => z.1.2) :=
      measurable_snd.comp measurable_subtype_coe
    let y : A → State ij.1 ij.2 S.Path := fun z => fixedState S hM z.1.2 z.2
    have hω : Measurable (fun z => (y z).paths) := by
      apply Measurable.of_eval
      intro i
      convert (hM.1.2.2.2.2.2.2.2.2.1 i).comp hx using 1
      funext z
      exact fixedState_paths S hM hcon z.1.2 z.2 i
    have hτ : ∀ τ, MeasurableSet {z | (y z).matching = τ} := by
      intro τ
      have heq : {z | (y z).matching = τ} =
          {z : A | ∀ i : ij.1, S.matchingCode z.1.2 i = (τ i : ℕ)} := by
        ext z
        constructor
        · intro hh i
          rw [← fixedState_matching S hM hcon z.1.2 z.2 i]
          exact congrArg (fun σ : ij.1 ≃ ij.2 => (σ i : ℕ)) hh
        · intro hh
          ext i
          exact (fixedState_matching S hM hcon z.1.2 z.2 i).trans (hh i)
      rw [heq]
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((hM.1.2.2.2.2.2.2.2.1 i).comp hx) measurable_const
    have hf := codedLikelihood_measurable S hM hr ij e he (fun z => z.1.1)
      (measurable_fst.comp measurable_subtype_coe) y hω hτ a
    convert hf using 1
    funext z
    exact (fixedState_likelihood S hM z.1.2 z.2 z.1.1 a).symm

theorem likelihoods_measurable (hM : S.MatchingLaws) (hcon : S.ConstructionLaws)
    (hgood : MeasurableSet S.good)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ}) [SFinite S.skelLaw] :
    (∀ a, Measurable (Function.uncurry (S.likelihood a))) ∧
    (∀ a, Measurable (S.groupDensity a)) ∧ Measurable S.density := by
  have hex := hM.2.2.2.2.2.2.2.1
  have hl : ∀ a, Measurable (Function.uncurry (S.likelihood a)) := fun a =>
    (rawLikelihood_measurable S hM hcon hr a).ite
      (hgood.preimage (hex.comp measurable_snd)) measurable_const
  have hg : ∀ a, Measurable (S.groupDensity a) := fun a => (hl a).lintegral_prod_left
  exact ⟨hl,hg,measurable_const.mul (Finset.measurable_sum _ fun a _ => hg a)⟩

end SFLean.Full.W.LNX050

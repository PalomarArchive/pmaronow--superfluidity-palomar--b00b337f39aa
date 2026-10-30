module

public import SFLean.W.CC01.Like.FiniteTables
public import SFLean.Full.Contrib.CC01.Stiffness.Residuals

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Like
open SFLean.Surgery SFLean.SkeletonB
open SFLean.Full.W.SGW022 (measurable_of_countable_cuts)

theorem measurable_raw_likelihood (S : SurgeryModel) (hS : S.MatchingLaws)
    (hrec : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ}) (a : ℕ) :
    Measurable (fun z : S.Skel × S.X =>
      likelihoodENN S.geom (S.rows (S.exposed z.2)) (S.fiber (S.exposed z.2))
        S.router a z.1 (S.decode z.2).matching (S.decode z.2).paths) := by
  have hf := hS.1
  obtain ⟨hrows, hslots, _, _, _, _, _, hmatching, hpaths, _⟩ := hf
  have hex : Measurable (fun z : S.Skel × S.X => S.exposed z.2) :=
    hS.2.2.2.2.2.2.2.1.comp measurable_snd
  apply measurable_of_countable_cuts (fun z : S.Skel × S.X =>
    (S.rowLabels (S.exposed z.2), S.slotLabels (S.exposed z.2)))
  · intro ij
    exact ((hrows.comp hex).prodMk (hslots.comp hex)) (measurableSet_singleton ij)
  · intro ij
    let A := {z : S.Skel × S.X //
      (S.rowLabels (S.exposed z.2), S.slotLabels (S.exposed z.2)) = ij}
    let e : A → Stratum S ij := fun z => ⟨S.exposed z.1.2, z.2⟩
    have he : Measurable e := (hex.comp measurable_subtype_coe).subtype_mk
    have hx : Measurable (fun z : A => z.1.2) :=
      measurable_snd.comp measurable_subtype_coe
    let y : A → State ij.1 ij.2 S.Path := fun z => fixedState S hS.1 z.1.2 z.2
    have hω : Measurable (fun z => (y z).paths) := by
      apply Measurable.of_eval
      intro i
      convert (hpaths i).comp hx using 1
      funext z
      exact fixed_paths S hS.1 hrec z.1.2 z.2 i
    have hτ : ∀ τ, MeasurableSet {z | (y z).matching = τ} := by
      intro τ
      have heq : {z | (y z).matching = τ} =
          {z | ∀ i : ij.1, S.matchingCode z.1.2 i = (τ i : ℕ)} := by
        ext z
        constructor
        · intro ht i
          exact (fixed_matching S hS.1 hrec z.1.2 z.2 i).symm.trans
            (congrArg (fun σ : ij.1 ≃ ij.2 => (σ i : ℕ)) ht)
        · intro ht
          ext i
          exact (fixed_matching S hS.1 hrec z.1.2 z.2 i).trans (ht i)
      rw [heq]
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((hmatching i).comp hx) measurable_const
    have hm := measurable_stratum_likelihood S hS hr ij e he
      (fun z => z.1.1) (measurable_fst.comp measurable_subtype_coe) y hω hτ a
    convert hm using 1
    funext z
    exact fixed_likelihood S hS z.1.2 z.2 a z.1.1

theorem measurable_likelihood (S : SurgeryModel) (hS : S.MatchingLaws)
    (hrec : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hg : MeasurableSet S.good)
    (hr : ∀ (B : Finset S.Cell) (γ : Option (Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ}) (a : ℕ) :
    Measurable (Function.uncurry (S.likelihood a)) := by
  have he : Measurable S.exposed := hS.2.2.2.2.2.2.2.1
  exact (measurable_raw_likelihood S hS hrec hr a).ite
    (hg.preimage (he.comp measurable_snd)) measurable_const

end SFLean.Full.W.CC01.Like

namespace SFLean.Full.W.CC01

theorem SurgeryLikelihoodMeasurableStatement_holds :
    SFLean.Full.Contrib.CC01.Stiffness.SurgeryLikelihoodMeasurableStatement := by
  intro S hS _ hg hc rc K h5 a
  obtain ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ := h5
  exact Like.measurable_likelihood S hS hc.2.2 hg.1 hr a

end SFLean.Full.W.CC01

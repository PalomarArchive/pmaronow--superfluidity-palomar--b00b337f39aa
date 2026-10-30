module

public import SFLean.Full.Surgery.GlobalNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW011
open SFLean.SkeletonB

variable (S : SurgeryModel)

lemma read_embed (hm : S.MatchingLaws) (hc : S.ConstructionLaws)
    {β : Type*} (f : (e : S.Exp) → SFLean.Surgery.State (S.I e) (S.J e) S.Path → β)
    (e : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    f (S.exposed (S.embed e y)) (S.decode (S.embed e y)) = f e y := by
  have rows := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have aux (e' : S.Exp) (z : SFLean.Surgery.State (S.I e') (S.J e') S.Path)
      (he : e' = e) (hz : S.embed e' z = S.embed e y) : f e' z = f e y := by
    subst e'
    exact congrArg (f e) ((rows e).2.2.2.2.2.2.2.2 hz)
  exact aux _ _ ((rows e).2.2.2.2.2.2.1 y) (hc.2.2 _)

lemma embed_measurableEmbedding (hm : S.MatchingLaws) (e : S.Exp) :
    MeasurableEmbedding (S.embed e) := by
  let : MeasurableSpace (S.I e ≃ S.J e) := ⊤
  let : StandardBorelSpace S.Path := hm.2.2.2.2.1
  let : StandardBorelSpace S.X := hm.2.2.2.1
  let eqv : SFLean.Surgery.State (S.I e) (S.J e) S.Path ≃ᵐ
      ((S.I e ≃ S.J e) × (S.I e → S.Path)) :=
    { toFun := fun x => (x.matching, x.paths)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := comap_measurable _
      measurable_invFun := measurable_comap_iff.mpr measurable_id }
  have rows := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e
  have hi := rows.2.2.2.2.2.2.2.2
  have hme := rows.2.2.2.2.2.1
  have hp : MeasurableEmbedding (S.embed e ∘ eqv.symm) :=
    (hme.comp eqv.symm.measurable).measurableEmbedding (hi.comp eqv.symm.injective)
  exact hp.comp eqv.measurableEmbedding

lemma likelihood_embed (hm : S.MatchingLaws) (hc : S.ConstructionLaws)
    (e : S.Exp) (he : e ∈ S.good) (a : ℕ) (Γ : S.Skel)
    (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    S.likelihood a Γ (S.embed e y) =
      SFLean.Surgery.likelihoodENN S.geom (S.rows e) (S.fiber e) S.router a Γ
        y.matching y.paths := by
  have h := read_embed S hm hc (fun e y =>
    if e ∈ S.good then SFLean.Surgery.likelihoodENN S.geom (S.rows e)
      (S.fiber e) S.router a Γ y.matching y.paths else 1) e y
  simpa only [SurgeryModel.likelihood, ite_eq_left he] using h

lemma bad_embed (hm : S.MatchingLaws) (hc : S.ConstructionLaws)
    (e : S.Exp) (a : ℕ) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    S.bad a (S.embed e y) = SFLean.Surgery.bad (S.rows e) a y.matching :=
  read_embed S hm hc (fun e y => SFLean.Surgery.bad (S.rows e) a y.matching) e y

end SFLean.Full.W.SGW011

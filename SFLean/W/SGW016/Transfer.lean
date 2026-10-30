module

public import SFLean.Full.Surgery.IntegrationNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW016
open SFLean.SkeletonB

variable (S : SurgeryModel)

theorem read_embed {β : Type} (hm : S.MatchingLaws) (hc : S.ConstructionLaws)
    (f : ∀ e, SFLean.Surgery.State (S.I e) (S.J e) S.Path → β)
    (e : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    f (S.exposed (S.embed e y)) (S.decode (S.embed e y)) = f e y := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩
  generalize hx : S.embed e y = x
  have he : S.exposed x = e := hx ▸ (hr e).2.2.2.2.2.2.1 y
  cases he
  apply congrArg (f (S.exposed x))
  exact (hr _).2.2.2.2.2.2.2.2 ((hc.2.2 x).trans hx.symm)

theorem likelihood_embed (hm : S.MatchingLaws) (hc : S.ConstructionLaws)
    (e : S.Exp) (he : e ∈ S.good) (a : ℕ) (Γ : S.Skel)
    (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    S.likelihood a Γ (S.embed e y) =
      SFLean.Surgery.likelihoodENN S.geom (S.rows e) (S.fiber e) S.router a Γ
        y.matching y.paths := by
  exact (read_embed S hm hc (fun e y => if e ∈ S.good then
    SFLean.Surgery.likelihoodENN S.geom (S.rows e) (S.fiber e) S.router a Γ
      y.matching y.paths else 1) e y).trans (if_pos he)

theorem vulnerable_embed (hm : S.MatchingLaws) (hc : S.ConstructionLaws)
    (e : S.Exp) (a : ℕ) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    S.vulnerable a (S.embed e y) = SFLean.Surgery.vuln (S.rows e) a y.matching :=
  read_embed S hm hc (fun e y => SFLean.Surgery.vuln (S.rows e) a y.matching) e y

end SFLean.Full.W.SGW016

module

public import SFLean.Full.Surgery.IntegrationNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW018
open SFLean.SkeletonB

theorem GroupGluingStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.GroupGluingStatement S := by
  intro hjoint _ hf r K p px lam εmax crec _ hi
  rcases hi with ⟨hm, _, _, _, h5, hgood, hcon, _⟩
  rcases h5 with ⟨_, _, _, hprob, _, _, _, _, _, hRoute, _⟩
  obtain ⟨_, hgroups, _⟩ := hjoint hm hgood hcon hRoute hprob
  rcases hm with ⟨_, _, _, _, _, _, hμ, hexp, hmap, hκ, hdis, _⟩
  letI := hμ
  letI := hκ
  letI := hprob
  intro a ha
  obtain ⟨hfamily, hgroup, hLm, hDm, hmix, hreverse⟩ := hgroups a ha
  letI := hfamily
  letI := hgroup
  have hD : ∀ᵐ e ∂S.ν,
      (S.cond e).bind (S.QGroup a) = (S.cond e).withDensity (S.groupDensity a) := by
    filter_upwards [hreverse] with e he
    have hu := hf.2.2.2.1 (S.cond e) S.skelLaw (S.QFamily a) (S.likelihood a)
      hLm (Filter.Eventually.of_forall he)
    rw [← hmix]
    exact hu.2.1
  have hDmap : ∀ᵐ e ∂(S.μ.map S.exposed),
      (S.cond e).bind (S.QGroup a) = (S.cond e).withDensity (S.groupDensity a) := by
    rwa [hmap]
  obtain ⟨hglobal, hac, hchi⟩ := hf.2.2.2.2.2 S.μ S.exposed hexp S.cond hdis
    (S.QGroup a) (fun _ x => S.groupDensity a x) (hDm.comp measurable_snd) hDmap
  refine ⟨hglobal, hac, ?_⟩
  rw [hmap] at hchi
  refine hchi.trans (lintegral_congr_ae ?_)
  filter_upwards [hD] with e he
  exact (SFLean.Variance.density_formula_final _ _ _ hDm he).symm

end SFLean.Full.W.SGW018

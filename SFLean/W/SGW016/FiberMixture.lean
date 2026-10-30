module

public import SFLean.W.SGW016.FiniteLikelihood

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW016
open SFLean.SkeletonB

variable (S : SurgeryModel)

theorem FiberMixtureStatement_holds : SFLean.Full.Surgery.FiberMixtureStatement S := by
  intro hjoint hfixed hm han hg hc hr hprob hcmp a ha
  rcases hjoint hm hg hc hr hprob with ⟨_, hj, _⟩
  rcases hj a ha with ⟨hmark, _, hmeas, _, _, hreverse⟩
  rcases hm with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  letI := hν
  letI := hκ
  letI := hprob
  letI := hmark
  have hgood : ∀ᵐ e ∂S.ν, e ∈ S.good := by
    rw [ae_iff]
    exact (measure_compl hg.1 (by rw [hg.2.1]; simp)).trans (by simp [hg.2.1])
  filter_upwards [hae, hgood, hreverse] with e he hegood herev
  have hemb := (hrows e).2.2.2.2.2.1
  have hmfull : S.MatchingLaws :=
    ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have hbound (Γ : S.Skel) :
      (∫⁻ x, S.likelihood a Γ x ^ 2 ∂S.cond e) ≤
        likelihoodBound S.geom (S.rows e) S.cmp a := by
    have hLm : Measurable (fun x => S.likelihood a Γ x ^ 2) :=
      (hmeas.comp (measurable_const.prodMk measurable_id)).pow_const 2
    rw [he.2, lintegral_map hLm hemb]
    simp_rw [likelihood_embed S hmfull hc e hegood]
    exact likelihood_square_bound S.geom (S.rows e) (S.fiber e) S.router S.cmp
      (hg.2.2 e hegood) hcmp han.2.2.1 a Γ
  have hfinite : (∫⁻ Γ, ∫⁻ x, S.likelihood a Γ x ^ 2 ∂S.cond e ∂S.skelLaw) < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono hbound)
    simpa using (likelihoodBound_ne_top S.geom (S.rows e) S.cmp a).lt_top
  exact ⟨hfinite,
    hfixed.2.2.2.1 (S.cond e) S.skelLaw (S.QFamily a) (S.likelihood a) hmeas
      (Filter.Eventually.of_forall herev),
    hfixed.2.2.2.2.1 (S.cond e) S.skelLaw (S.QFamily a) (S.likelihood a) hmeas
      (Filter.Eventually.of_forall herev) hfinite⟩

end SFLean.Full.W.SGW016

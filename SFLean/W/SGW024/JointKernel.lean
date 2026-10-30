module

public import SFLean.W.SGW024.Completion

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW024

lemma likelihood_embed (S : SFLean.SkeletonB.SurgeryModel)
    (hc : S.ConstructionLaws)
    (hexp : ∀ E y, S.exposed (S.embed E y) = E)
    (hinj : ∀ E, Function.Injective (S.embed E))
    (E : S.Exp) (y : SFLean.Surgery.State (S.I E) (S.J E) S.Path) (a : ℕ) (Γ : S.Skel) :
    S.likelihood a Γ (S.embed E y) =
      if E ∈ S.good then
        SFLean.Surgery.likelihoodENN S.geom (S.rows E) (S.fiber E) S.router a Γ
          y.matching y.paths else 1 := by
  generalize hx : S.embed E y = x
  have he : S.exposed x = E := hx ▸ hexp E y
  subst E
  have hy : S.decode x = y := hinj _ ((hc.2.2 x).trans hx.symm)
  simp only [SFLean.SkeletonB.SurgeryModel.likelihood, hy]

lemma accepted_mass_ae (S : SFLean.SkeletonB.SurgeryModel) (hc : S.ConstructionLaws)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) (E : S.Exp) (hE : E ∈ S.good)
    (hgood : SFLean.Surgery.GoodFiber S.geom (S.rows E) (S.fiber E) S.router S.cmp)
    (hrev : SFLean.Surgery.LemSurgeryReverseStatement S.geom (S.rows E) (S.fiber E)
      S.router S.cmp) (Γ : S.Skel) :
    ∀ᵐ y ∂(S.fiber E).μE,
      S.accepted a (Γ, S.embed E y) Set.univ =
        ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows E) a,
          u.R S.router y.matching Γ := by
  filter_upwards [(S.fiber E).ae_permitted_μE hgood.1.2.2.1] with y hy
  have hact := (hc.1 a ha).2.2 E hE Γ (fun _ => 1) measurable_const y
  simp only [lintegral_one] at hact
  rw [hact]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hr : u.R S.router y.matching Γ = 0
  · simp [SFLean.Surgery.Fiber.qAct, hr]
  · exact (hrev.1 hgood a u Γ y.matching y.paths (pos_iff_ne_zero.mpr hr) hy).2.2.2.2

lemma fiber_density (S : SFLean.SkeletonB.SurgeryModel) (hc : S.ConstructionLaws)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) (E : S.Exp) (hE : E ∈ S.good)
    (hgood : SFLean.Surgery.GoodFiber S.geom (S.rows E) (S.fiber E) S.router S.cmp)
    (hrev : SFLean.Surgery.LemSurgeryReverseStatement S.geom (S.rows E) (S.fiber E)
      S.router S.cmp) (Γ : S.Skel)
    (hemb : Measurable (S.embed E))
    (hcond : S.cond E = ((S.fiber E).μE).map (S.embed E))
    (hL : Measurable (S.likelihood a Γ))
    (hLeq : ∀ y, S.likelihood a Γ (S.embed E y) =
      SFLean.Surgery.likelihoodENN S.geom (S.rows E) (S.fiber E) S.router a Γ
        y.matching y.paths) :
    (S.cond E).bind ((S.QFamily a).sectR Γ) =
      (S.cond E).withDensity (S.likelihood a Γ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hL hf, hcond]
  rw [lintegral_map hf.lintegral_kernel hemb, lintegral_map (hL.mul hf) hemb]
  calc
    _ = (S.fiber E).mean
        (SFLean.Surgery.completedAct S.geom (S.rows E) (S.fiber E) S.router a Γ
          (fun τ ω => f (S.embed E ⟨τ, ω⟩))) := by
      apply lintegral_congr_ae
      filter_upwards [accepted_mass_ae S hc a ha E hE hgood hrev Γ] with y hy
      change (∫⁻ z, f z ∂S.QFamily a (Γ, S.embed E y)) = _
      rw [family_lintegral S a Γ (S.embed E y) f hf,
        (hc.1 a ha).2.2 E hE Γ f hf y, hy]
      exact add_comm _ _
    _ = _ := (hrev.2.2 hgood a Γ).2.2 _
      (fun τ => hf.comp (hemb.comp (SFLean.Surgery.measurable_state_mk τ)))
    _ = _ := by
      apply lintegral_congr
      intro y
      change _ = S.likelihood a Γ (S.embed E y) * f (S.embed E y)
      rw [hLeq]

theorem JointKernelStatement_holds (S : SFLean.SkeletonB.SurgeryModel) :
    SFLean.Full.Surgery.JointKernelStatement S := by
  intro hL hD hd hfixed hMatching hGood hc _ hp
  rcases hMatching with ⟨hMF, hC, hEB, hXB, hPB, hν, hμ, hexp, hmap, hκ, hdis,
    hm, hM, hmst, hgeom, hlaws, hrows, hae⟩
  have : IsProbabilityMeasure S.ν := hν
  have : IsProbabilityMeasure S.skelLaw := hp
  have hgroup (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) :=
    group_completion S a (hc.1 a ha).1
  refine ⟨SFLean.Variance.completion_markov _
    (average_subprob S hm hc (fun a ha => (hgroup a ha).1)), ?_, hd⟩
  intro a ha
  refine ⟨family_markov S a (hc.1 a ha).1,
    SFLean.Variance.completion_markov _ (hgroup a ha).1,
    hL a, hD a, (hgroup a ha).2, ?_⟩
  have hgoodAE : ∀ᵐ E ∂S.ν, E ∈ S.good :=
    (mem_ae_iff_prob_eq_one hGood.1).2 hGood.2.1
  filter_upwards [hae, hgoodAE] with E hE hgoodE
  intro Γ
  apply fiber_density S hc a ha E hgoodE (hGood.2.2 E hgoodE)
    ((hfixed.1 E).2.2.1) Γ (hrows E).2.2.2.2.2.1 hE.2
    ((hL a).comp measurable_prodMk_left)
  intro y
  simpa only [ite_eq_left hgoodE] using likelihood_embed S hc
    (fun E => (hrows E).2.2.2.2.2.2.1)
    (fun E => (hrows E).2.2.2.2.2.2.2.2) E y a Γ

end SFLean.Full.W.SGW024

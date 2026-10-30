module

public import SFLean.Full.Surgery.GlobalNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW014
open SFLean.SkeletonB

/-- Accepted image laws are dominated by their completed image laws. -/
lemma accepted_comp_ac {X : Type} [MeasurableSpace X] (μ : Measure X)
    (q : Kernel X X) (h : SFLean.Variance.completion q ∘ₘ μ ≪ μ) : q ∘ₘ μ ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  have hzero := h hz
  rw [Measure.bind_apply hs (SFLean.Variance.completion q).aemeasurable] at hzero
  rw [Measure.bind_apply hs q.aemeasurable]
  apply le_antisymm _ bot_le
  change (∫⁻ x, q x s ∂μ) ≤ (0 : ℝ≥0∞)
  rw [← hzero]
  apply lintegral_mono
  intro x
  change q x s ≤ (q x + (1 - q x Set.univ) • Measure.dirac x) s
  rw [Measure.add_apply]
  exact le_self_add

/-- Completing an absolutely continuous accepted image preserves absolute continuity. -/
lemma completion_comp_ac {X : Type} [MeasurableSpace X] (μ : Measure X)
    (q : Kernel X X) (h : q ∘ₘ μ ≪ μ) : SFLean.Variance.completion q ∘ₘ μ ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  have hzero := h hz
  rw [Measure.bind_apply hs q.aemeasurable] at hzero
  rw [Measure.bind_apply hs (SFLean.Variance.completion q).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [(lintegral_eq_zero_iff (q.measurable_coe hs)).mp hzero,
    measure_eq_zero_iff_ae_notMem.mp hz] with x hqx hx
  change (q x + (1 - q x Set.univ) • Measure.dirac x) s = 0
  simp [Measure.add_apply, Measure.smul_apply, hqx, Measure.dirac_apply' x hs, hx]

variable (S : SurgeryModel)

/-- Sign-independent global absolute continuity from the conditional mixture densities. -/
lemma global_image_ac (hf : SFLean.Full.Surgery.FixedFiberStatement S)
    (hj : JointConstructionStatement S) (hM : S.MatchingLaws) (hg : GoodSetLaws S)
    (hc : S.ConstructionLaws) (hroute : ∀ (B : Finset S.Cell)
      (γ : Option (SFLean.Surgery.Route S.geom)),
      MeasurableSet {Γ | S.router.route B Γ = γ})
    (hprob : IsProbabilityMeasure S.skelLaw) : S.μ.bind S.Q ≪ S.μ := by
  rcases hM with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  let := hν
  let := hμ
  let := hκ
  let := hprob
  have hmatching : S.MatchingLaws :=
    ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
      hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have hjoint := hj hmatching hg hc hroute hprob
  have hgroup : ∀ a ∈ Finset.Icc 1 S.m, S.μ.bind (S.QGroup a) ≪ S.μ := by
    intro a ha
    rcases hjoint.2.1 a ha with ⟨hfamily,hgroup,hL,hD,hmix,hfiber⟩
    let := hfamily
    let := hgroup
    have hd : ∀ᵐ e ∂S.ν,
        S.QGroup a ∘ₘ S.cond e = (S.cond e).withDensity (S.groupDensity a) := by
      filter_upwards [hfiber] with e he
      have hu := hf.2.2.2.1 (S.cond e) S.skelLaw (S.QFamily a) (S.likelihood a)
        hL (Filter.Eventually.of_forall he)
      change _ = (S.cond e).withDensity (fun x => ∫⁻ Γ, S.likelihood a Γ x ∂S.skelLaw)
      rw [← hmix]
      exact hu.2.1
    have hdmap : ∀ᵐ e ∂S.μ.map S.exposed,
        S.QGroup a ∘ₘ S.cond e = (S.cond e).withDensity (S.groupDensity a) := by
      simpa only [hmap] using hd
    exact (hf.2.2.2.2.2 S.μ S.exposed hexp S.cond hdis (S.QGroup a)
      (fun _ x => S.groupDensity a x) (hD.comp measurable_snd) hdmap).2.1
  have haccepted : ∀ a ∈ Finset.Icc 1 S.m, S.qGroup a ∘ₘ S.μ ≪ S.μ := by
    intro a ha
    exact accepted_comp_ac S.μ (S.qGroup a) (hgroup a ha)
  apply completion_comp_ac S.μ S.averageAccepted
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.bind_apply hs S.averageAccepted.aemeasurable]
  simp_rw [hc.2.1]
  rw [lintegral_const_mul _ (Finset.measurable_sum _
    (fun a _ => (S.qGroup a).measurable_coe hs)),
    lintegral_finsetSum _ (fun a _ => (S.qGroup a).measurable_coe hs)]
  have hzero : ∀ a ∈ Finset.Icc 1 S.m, (∫⁻ x, S.qGroup a x s ∂S.μ) = 0 := by
    intro a ha
    simpa only [Measure.bind_apply hs (S.qGroup a).aemeasurable] using haccepted a ha hz
  simp only [Finset.sum_eq_zero hzero, mul_zero]

/-- Exact divergence disintegration, with no sign restriction on the route coefficient. -/
theorem FinalDisintegrationStatement_holds :
    SFLean.Full.Surgery.FinalDisintegrationStatement S := by
  intro hpres hf hj _h8 r K p px lam εmax crec hi
  have hmatching := hi.1
  have hg := hi.2.2.2.2.2.1
  have hc := hi.2.2.2.2.2.2.1
  rcases hi.2.2.2.2.1 with ⟨hG,hCell,henvm,hprob,hk,hp0,hpenv,hR,hRc,
    hroute,hList,hbad,hvuln,h5a,h5c,h5d⟩
  have hac := global_image_ac S hf hj hmatching hg hc hroute hprob
  have hp := hpres hf hmatching hg hc
  rcases hmatching with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  let := hX
  let := hμ
  let := hκ
  let := (hj hi.1 hg hc hroute hprob).1
  have hd := SFLean.Variance.lem_var_fibers_core_final S.μ S.exposed hexp S.cond hdis
    S.Q hp ((S.μ.bind S.Q).rnDeriv S.μ) (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  refine ⟨hp, ?_⟩
  simpa only [SFLean.Variance.FiberDivergenceHolds, hmap] using hd.2

end SFLean.Full.W.SGW014

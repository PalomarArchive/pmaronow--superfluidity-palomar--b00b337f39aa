module

public import SFLean.W.SGW014.Support

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW014
open SFLean.SkeletonB

variable (S : SurgeryModel)

/-- On permitted states in a good fiber, accepted mass is the routing indicator. -/
lemma accepted_mass_of_permitted (hf : SFLean.Full.Surgery.FixedFiberStatement S)
    (hM : S.MatchingLaws) (hg : GoodSetLaws S) (hc : S.ConstructionLaws)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) (x : S.X)
    (hx : S.exposed x ∈ S.good) (hp : codedPermittedState S x) (Γ : S.Skel) :
    S.accepted a (Γ,x) Set.univ =
      if S.router.route (S.bad a x) Γ = none then 0 else 1 := by
  let e := S.exposed x
  let y := S.decode x
  have he (e : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
      S.exposed (S.embed e y) = e := by
    rcases hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e with ⟨_,_,_,_,_,_,h,_,_⟩
    exact h y
  have hpy : (S.fiber e).PermittedOn y.matching Finset.univ y.paths := by
    apply (codedPermittedState_embed S hM.1 he e y).mp
    simpa only [e, y, hc.2.2 x] using hp
  have hact := (hc.1 a ha).2.2 e hx Γ (fun _ => 1) measurable_const y
  simp only [lintegral_one, show S.embed e y = x from hc.2.2 x] at hact
  rw [hact]
  calc
    _ = ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
        u.R S.router y.matching Γ := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hz : u.R S.router y.matching Γ = 0
      · simp [SFLean.Surgery.Fiber.qAct, hz]
      · exact (((hf.1 e).2.2.1.1 (hg.2.2 e hx) a u Γ y.matching y.paths
          (pos_iff_ne_zero.mpr hz) hpy).2.2.2.2)
    _ = _ := SFLean.Surgery.outgoing_mass_final S.geom (S.rows e) S.router
      (hg.2.2 e hx).1.2.1 (hg.2.2 e hx).2.2.2 a y.matching Γ

/-- Integrated accepted group mass is the routing-success probability. -/
theorem AcceptanceMassStatement_holds : SFLean.Full.Surgery.AcceptanceMassStatement S := by
  intro hf hM hg hc hprob _hroute a ha
  rcases hM with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  let := hν
  let := hμ
  let := hprob
  have hmatching : S.MatchingLaws :=
    ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
      hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have hgood : ∀ᵐ e ∂S.ν, e ∈ S.good := by
    apply (ae_mem_iff_measure_eq hg.1.nullMeasurableSet).mpr
    simpa only [measure_univ] using hg.2.1
  have hgoodx : ∀ᵐ x ∂S.μ, S.exposed x ∈ S.good := by
    rw [← hmap] at hgood
    exact (ae_map_iff hexp.aemeasurable hg.1).mp hgood
  let A : Set (S.X × S.Skel) := {z | S.router.route (S.bad a z.1) z.2 ≠ none}
  let mass : S.X × S.Skel → ℝ≥0∞ := fun z => S.accepted a (z.2,z.1) Set.univ
  have hmass : Measurable mass :=
    ((S.accepted a).measurable_coe MeasurableSet.univ).comp measurable_swap
  have heq : mass =ᵐ[S.μ.prod S.skelLaw] A.indicator 1 := by
    have hs : ∀ᵐ x ∂S.μ, S.exposed x ∈ S.good ∧ codedPermittedState S x :=
      hgoodx.and (ae_codedPermittedState S hmatching)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
    change S.accepted a (z.2,z.1) Set.univ = A.indicator 1 z
    rw [accepted_mass_of_permitted S hf hmatching hg hc a ha z.1 hz.1 hz.2 z.2]
    by_cases hr : S.router.route (S.bad a z.1) z.2 = none <;>
      simp [A, hr]
  have hA : NullMeasurableSet A (S.μ.prod S.skelLaw) :=
    (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).mp (hmass.aemeasurable.congr heq)
  calc
    (∫⁻ x, S.qGroup a x Set.univ ∂S.μ) =
        ∫⁻ x, ∫⁻ Γ, S.accepted a (Γ,x) Set.univ ∂S.skelLaw ∂S.μ := by
      apply lintegral_congr
      intro x
      exact SFLean.Variance.completion_glue_mixture_apply S.skelLaw (S.accepted a)
        x Set.univ MeasurableSet.univ
    _ = ∫⁻ z, mass z ∂(S.μ.prod S.skelLaw) :=
      (lintegral_prod mass hmass.aemeasurable).symm
    _ = ∫⁻ z, A.indicator 1 z ∂(S.μ.prod S.skelLaw) := lintegral_congr_ae heq
    _ = _ := lintegral_indicator_one₀ hA

end SFLean.Full.W.SGW014

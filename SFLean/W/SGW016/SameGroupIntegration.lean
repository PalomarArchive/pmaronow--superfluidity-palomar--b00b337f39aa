module

public import SFLean.W.SGW016.SignedExpansion
public import SFLean.W.SGW016.Envelope
public import SFLean.Full.Surgery.Scalars

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW016
open SFLean.SkeletonB

variable (S : SurgeryModel)

theorem SameGroupIntegrationStatement_holds : SFLean.Full.Surgery.SameGroupIntegrationStatement S := by
  intro hstep hfixed r K p px lam εmax crec hch hi
  have hnum := SFLean.Full.Surgery.correctedNumerics S r K p px lam εmax crec hch hi
  have hcrec : 0 < crec := hnum.1
  rcases hi with ⟨hm, han, h4, h4p, h5, hg, hc, hn⟩
  rcases hn with ⟨hK,hK0,hp,hpx,hlam,hM,hε,hεκ,hrec,hpmin,hpxenv,heps,hη⟩
  rcases h5 with ⟨hG,hC,henv,hprob,hκ,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  have h5full : H5 S r K :=
    ⟨hG,hC,henv,hprob,hκ,hp0,hpenv,hR,hRc,hRoute,hList,hbad,hvuln,h5a,h5c,h5d⟩
  have hcmp : SFLean.Surgery.ComparisonParameters S.cmp := by
    refine ⟨hR, ?_⟩
    have hη' := hη.trans hnum.2.2.2.1.2
    have hηreal : (S.cmp.ηloc : ℝ) ≤ 1/2 := by linarith
    exact_mod_cast hηreal
  have hcFactor : 0 ≤ SFLean.Surgery.sameGroupFactor εmax crec :=
    div_nonneg (by norm_num) hnum.2.2.1.le
  have hstep' := hstep hm han hg hc hRoute hprob hcmp
  rcases hm with ⟨hMF,hCt,hE,hX,hP,hν,hμ,hexp,hmap,hcond,hdis,
    hm,hMN,hmst,hgeom,hlaws,hrows,hae⟩
  have hmfull : S.MatchingLaws :=
    ⟨hMF,hCt,hE,hX,hP,hν,hμ,hexp,hmap,hcond,hdis,hm,hMN,hmst,hgeom,hlaws,hrows,hae⟩
  letI := hν
  letI := hprob
  letI := hcond
  have hgood : ∀ᵐ e ∂S.ν, e ∈ S.good := by
    rw [ae_iff]
    exact (measure_compl hg.1 (by rw [hg.2.1]; simp)).trans (by simp [hg.2.1])
  intro a ha
  filter_upwards [hae, hgood, hstep' a ha] with e he hegood hmix
  have hemb := (hrows e).2.2.2.2.2.1
  have hge := hg.2.2 e hegood
  have hsigned := hmix.2.2
  unfold SFLean.Variance.MixtureSignedHolds at hsigned
  rw [group_mixture S hc hprob a ha] at hsigned
  have henvm := envelope_measurable S r K h5full a εmax crec
  have hlocal (Γ Γ' : S.Skel) :=
    SFLean.Surgery.fiber_same_group_final S.geom (S.rows e) (S.fiber e) S.router S.cmp
      hge hcmp han.2.2.1 hRc lam εmax crec r.Cch hlam
      (by simpa only [(hrows e).2.1, (hrows e).2.2.1] using hM)
      hε hch hrec
      (by simpa only [(hrows e).2.2.1] using heps) a Γ Γ'
      (fun σ => h5c Γ Γ' _ _
        (by rw [← (hrows e).1]; exact Finset.filter_subset _ _)
        (SFLean.Surgery.a9_bad_subset_vuln (S.rows e) a σ))
  have hpoint : ∀ᵐ z : S.Skel × S.Skel ∂(S.skelLaw.prod S.skelLaw),
      ENNReal.ofReal (∫ x, ((S.likelihood a z.1 x).toReal-1) *
        ((S.likelihood a z.2 x).toReal-1) ∂S.cond e) ≤
      ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec) *
        ∫⁻ x, ENNReal.ofReal (envelope S a εmax crec x z) ∂S.cond e := by
    filter_upwards [hsigned.2.1] with z hz
    have htrans : (∫ x, ((S.likelihood a z.1 x).toReal-1) *
        ((S.likelihood a z.2 x).toReal-1) ∂S.cond e) =
        ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
        ∑ v : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
          SFLean.Surgery.signedPair (S.rows e) (S.fiber e) S.router u v z.1 z.2 := by
      rw [he.2] at hz ⊢
      rw [integral_map hemb.aemeasurable hz.aestronglyMeasurable]
      simp_rw [likelihood_embed S hmfull hc e hegood]
      exact signed_likelihood_expansion S.geom (S.rows e) (S.fiber e) S.router S.cmp
        hge hcmp han.2.2.1 a z.1 z.2
    rw [htrans]
    calc
      _ ≤ ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec *
          (S.fiber e).matchingMean (fun σ => Real.exp
            (2*εmax*SFLean.Surgery.encounter S.geom S.cmp.R
              (S.router.skelCells z.1) (S.router.skelCells z.2) +
             2*crec*SFLean.Surgery.Astar S.router S.cmp.Rc
              (SFLean.Surgery.vuln (S.rows e) a σ) z.1 z.2)-1)) :=
        ENNReal.ofReal_le_ofReal (hlocal z.1 z.2).2.2
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hcFactor]
        apply mul_le_mul_right
        have hmarg := ofReal_matchingMean (S.fiber e) he.1
          (fun σ => Real.exp (2*εmax*SFLean.Surgery.encounter S.geom S.cmp.R
              (S.router.skelCells z.1) (S.router.skelCells z.2) +
            2*crec*SFLean.Surgery.Astar S.router S.cmp.Rc
              (SFLean.Surgery.vuln (S.rows e) a σ) z.1 z.2)-1)
          (fun σ => by
            apply sub_nonneg.mpr
            apply Real.one_le_exp
            positivity)
        have hmEnv : Measurable (fun x => ENNReal.ofReal (envelope S a εmax crec x z)) :=
          (henvm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [he.2, lintegral_map hmEnv hemb]
        simp_rw [envelope, vulnerable_embed S hmfull hc]
        exact hmarg
  calc
    SFLean.Variance.chiSq ((S.cond e).bind (S.QGroup a)) (S.cond e) =
        ENNReal.ofReal (∫ z, ∫ x, ((S.likelihood a z.1 x).toReal-1) *
          ((S.likelihood a z.2 x).toReal-1) ∂S.cond e
          ∂(S.skelLaw.prod S.skelLaw)) := by
      rw [← hsigned.2.2.2, ENNReal.ofReal_toReal hsigned.1.ne]
    _ ≤ ∫⁻ z, ENNReal.ofReal (∫ x, ((S.likelihood a z.1 x).toReal-1) *
        ((S.likelihood a z.2 x).toReal-1) ∂S.cond e)
        ∂(S.skelLaw.prod S.skelLaw) := ofReal_integral_le hsigned.2.2.1
    _ ≤ ∫⁻ z, ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec) *
        (∫⁻ x, ENNReal.ofReal (envelope S a εmax crec x z) ∂S.cond e)
        ∂(S.skelLaw.prod S.skelLaw) := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec) *
        ∫⁻ x, ∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (envelope S a εmax crec x (Γ,Γ'))
          ∂S.skelLaw ∂S.skelLaw ∂S.cond e := by
      rw [lintegral_const_mul _ henvm.ennreal_ofReal.lintegral_prod_left]
      congr 1
      calc
        _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (envelope S a εmax crec x z)
            ∂(S.skelLaw.prod S.skelLaw) ∂S.cond e :=
          (lintegral_lintegral_swap henvm.ennreal_ofReal.aemeasurable).symm
        _ = _ := by
          apply lintegral_congr
          intro x
          exact lintegral_prod _ (henvm.ennreal_ofReal.comp
            (measurable_const.prodMk measurable_id)).aemeasurable

end SFLean.Full.W.SGW016

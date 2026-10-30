module

public import SFLean.W.SGW011.Common

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW011
open SFLean.SkeletonB
open SFLean.Full.Surgery

variable (S : SurgeryModel)

theorem CrossFiberEstimateStatement_holds : CrossFiberEstimateStatement S := by
  intro hpair hfixed hnum r K p px lam εmax crec hch hinput
  have hθ := (hnum r K p px lam εmax crec hch hinput).2.2.2.1.2
  rcases hinput with ⟨hm, han, h4, h4p, h5, hg, hc, hn⟩
  rcases h5 with ⟨hG, hC, henv, hprob, hk, hp0, hpenv, hR, hRc, hRoute, hList,
    hbad, hvuln, h5a, h5c, h5d⟩
  rcases hn with ⟨hK, hK0, hp, hpx, hlam, hM, hε, hεk, hrec, hpmin, hpxenv, heps, hη⟩
  have hcmp : SFLean.Surgery.ComparisonParameters S.cmp := by
    refine ⟨hR, ?_⟩
    have hηreal : (S.cmp.ηloc : ℝ) ≤ 1 / 2 := by linarith
    exact_mod_cast hηreal
  have hball := han.2.2.1
  have htransport := hpair hfixed hm hg hc hcmp hball
  let : IsProbabilityMeasure S.ν := hm.2.2.2.2.2.1
  have hgood : ∀ᵐ e ∂S.ν, e ∈ S.good := by
    rw [ae_iff]
    change S.ν S.goodᶜ = 0
    rw [measure_compl hg.1 (by simp), hg.2.1]
    simp
  have hrows := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro a ha b hb hab
  filter_upwards [htransport, hgood, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    with e ht he hcond
  rintro ⟨Γ, Γ'⟩
  have hge := hg.2.2 e he
  have hba (c : ℕ) (σ : S.I e ≃ S.J e) :
      SFLean.Surgery.bad (S.rows e) c σ ⊆ S.active := by
    rw [← (hrows e).1]
    exact Finset.filter_subset _ _
  have hcross := SFLean.Surgery.fiber_cross_group_final S.geom (S.rows e) (S.fiber e)
    S.router S.cmp hge hcmp hball r.Cch a b hab Γ Γ'
    (fun σ => h5c Γ Γ' _ ∅ (Finset.union_subset (hba a σ) (hba b σ))
      (Finset.empty_subset _))
  let f : (S.I e ≃ S.J e) → ℝ := fun σ =>
    Real.exp (8 * (S.cmp.ηloc : ℝ) * SFLean.Surgery.Xab (S.rows e)
      S.router S.cmp.R S.cmp.Rc r.Cch a b σ Γ Γ') - 1
  have henvpull (x : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
      crossEnvelope S r.Cch a b (Γ, Γ') (S.embed e x) = f x.matching := by
    simp only [crossEnvelope, bad_embed S hm hc]
    rfl
  have hi : Integrable (crossEnvelope S r.Cch a b (Γ, Γ')) (S.cond e) := by
    rw [hcond.2]
    apply (embed_measurableEmbedding S hm e).integrable_map_iff.mpr
    change Integrable (fun x => crossEnvelope S r.Cch a b (Γ, Γ') (S.embed e x))
      (S.fiber e).μE
    simpa only [henvpull] using (S.fiber e).integrable_matching hcond.1 f
  have hint : (∫ x, crossEnvelope S r.Cch a b (Γ, Γ') x ∂S.cond e) =
      (S.fiber e).matchingMean f := by
    rw [hcond.2, (embed_measurableEmbedding S hm e).integral_map]
    simp_rw [henvpull]
    exact (S.fiber e).integral_matching_eq hcond.1 f
  refine ⟨hi, ?_⟩
  rw [(ht a b Γ Γ').2, hint]
  exact hcross.2.2.1.trans hcross.2.2.2

end SFLean.Full.W.SGW011

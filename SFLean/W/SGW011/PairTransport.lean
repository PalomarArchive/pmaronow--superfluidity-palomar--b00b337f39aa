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

def centeredTerm (e : S.Exp) (a : ℕ) (Γ : S.Skel)
    (u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a)
    (x : SFLean.Surgery.State (S.I e) (S.J e) S.Path) : ℝ :=
  (SFLean.Surgery.incoming (S.rows e) (S.fiber e) S.router u Γ
    x.matching x.paths).toReal - (u.R S.router x.matching Γ).toReal

lemma centered_fiber (e : S.Exp)
    (hg : SFLean.Surgery.GoodFiber S.geom (S.rows e) (S.fiber e) S.router S.cmp)
    (hp : SFLean.Surgery.ComparisonParameters S.cmp)
    (hb : SFLean.Surgery.BallBound S.geom S.cmp.Rint S.cmp.Cint)
    (a : ℕ) (Γ : S.Skel) :
    ∀ᵐ x ∂(S.fiber e).μE,
      (SFLean.Surgery.likelihoodENN S.geom (S.rows e) (S.fiber e) S.router a Γ
          x.matching x.paths).toReal - 1 =
        ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
          centeredTerm S e a Γ u x := by
  have hall : ∀ᵐ x ∂(S.fiber e).μE,
      ∀ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
        SFLean.Surgery.incoming (S.rows e) (S.fiber e) S.router u Γ
          x.matching x.paths ≠ ⊤ :=
    ae_all_iff.mpr fun u =>
      (SFLean.Surgery.density_l2_final S.geom (S.rows e) (S.fiber e) S.router S.cmp
        hg hp hb a u Γ).1
  filter_upwards [hall] with x hx
  have hs := SFLean.Surgery.B7.sum_rate_le_one S.geom (S.rows e) (S.fiber e)
    S.router S.cmp (SFLean.Surgery.outgoing_mass_final S.geom (S.rows e) S.router)
    hg a x.matching Γ
  have hsub : (1 - ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
      u.R S.router x.matching Γ) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (by simp) tsub_le_self
  have hcf : (∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
      SFLean.Surgery.incoming (S.rows e) (S.fiber e) S.router u Γ
        x.matching x.paths) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun u _ => hx u)
  unfold SFLean.Surgery.likelihoodENN centeredTerm
  rw [ENNReal.toReal_add hsub hcf, ENNReal.toReal_sub_of_le hs (by simp),
    ENNReal.toReal_sum (fun u _ => hx u),
    ENNReal.toReal_sum (fun u _ => SFLean.Surgery.B14.rate_ne_top S.router u _ Γ),
    Finset.sum_sub_distrib]
  simp only [ENNReal.toReal_one]
  ring

theorem PairTransportStatement_holds : PairTransportStatement S := by
  intro hf hm hg hc hp hb
  let : IsProbabilityMeasure S.ν := hm.2.2.2.2.2.1
  have hgood : ∀ᵐ e ∂S.ν, e ∈ S.good := by
    rw [ae_iff]
    change S.ν S.goodᶜ = 0
    rw [measure_compl hg.1 (by simp), hg.2.1]
    simp
  filter_upwards [hgood, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] with e he hcond
  intro a b Γ Γ'
  have hge := hg.2.2 e he
  have hs := fun (u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a)
      (v : SFLean.Surgery.LabeledRoute S.geom (S.rows e) b) =>
    (hf.2.2.1 e hge hp hb a b u v Γ Γ').2
  have hi (u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a) :=
    integrable_finsetSum Finset.univ (fun v _ => (hs u v).1)
  have hall := integrable_finsetSum Finset.univ (fun u _ => hi u)
  have hex : (FiberCrossProduct S a b (Γ, Γ') ∘ S.embed e) =ᵐ[(S.fiber e).μE]
      (fun x => ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
        ∑ v : SFLean.Surgery.LabeledRoute S.geom (S.rows e) b,
          centeredTerm S e a Γ u x * centeredTerm S e b Γ' v x) := by
    filter_upwards [centered_fiber S e hge hp hb a Γ,
      centered_fiber S e hge hp hb b Γ'] with x hxa hxb
    simp only [Function.comp_apply, FiberCrossProduct, likelihood_embed S hm hc e he,
      hxa, hxb]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hcond.2]
  refine ⟨(embed_measurableEmbedding S hm e).integrable_map_iff.mpr (hall.congr hex.symm), ?_⟩
  rw [(embed_measurableEmbedding S hm e).integral_map]
  calc
    _ = ∫ x, ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
        ∑ v : SFLean.Surgery.LabeledRoute S.geom (S.rows e) b,
          centeredTerm S e a Γ u x * centeredTerm S e b Γ' v x ∂(S.fiber e).μE :=
      integral_congr_ae hex
    _ = _ := by
      unfold centeredTerm
      rw [integral_finsetSum Finset.univ (fun u _ => hi u)]
      apply Finset.sum_congr rfl
      intro u _
      rw [integral_finsetSum Finset.univ (fun v _ => (hs u v).1)]
      exact Finset.sum_congr rfl (fun v _ => (hs u v).2)

end SFLean.Full.W.SGW011

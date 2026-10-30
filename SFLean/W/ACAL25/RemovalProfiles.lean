module

public import SFLean.W.ACAL25.Profile
public import SFLean.W.ACAL25.Masks

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem RemovalProfilesStatement_holds :
    SFLean.Full.Contrib.ACAL.RemovalProfilesStatement := by
  intro h
  obtain ⟨chi, D, hD, hc, hd⟩ := h
  let Dn : ℝ≥0 := ⟨D, hD.le⟩
  let C : ℝ := 108*D^2+3457
  have hC : 0 < C := by dsimp [C]; positivity
  have hCgrad : 108*D^2 ≤ C := by dsimp [C]; linarith
  have hCmask : 3457 ≤ C := by dsimp [C]; nlinarith [sq_nonneg D]
  refine ⟨chi, C, hc, hC, ?_⟩
  intro p hg A hA
  have hsites : sitesValid p.geometry A := hA.1
  have hs := centralRoot_smooth p.geometry hg A chi hc
  have hd' : ∀ t, |deriv chi t| ≤ Dn := hd
  have hnonneg (X : Config p.N) : 0 ≤ particleSum (centralProfileV2 p.geometry A chi) X :=
    Finset.sum_nonneg fun i _ => (centralProfile_mem p.geometry hg A hsites chi hc (X i)).1
  have hgradient (X : Config p.N) :
      gradientSq (particleSum (centralProfileV2 p.geometry A chi)) X ≤
        C*particleSum (centralProfileV2 p.geometry A chi) X := by
    have hb := particleSum_central_gradient p.geometry hg A hsites chi hc Dn hd' X
    exact hb.trans (mul_le_mul_of_nonneg_right hCgrad (hnonneg X))
  have hprofile : ShortageProfileStatement p A (centralProfileV2 p.geometry A chi) C :=
    ⟨particleSum_central_multiplier p.geometry hg A hsites chi hc Dn hd' p.N,
      centralProfile_mem p.geometry hg A hsites chi hc,
      particleSum_central_le_cells p.geometry hg A hsites chi hc,
      Filter.Eventually.of_forall hgradient⟩
  refine ⟨⟨hC, chi, hc, rfl, hs, hprofile,
    centralProfile_one p.geometry hg A hsites chi hc,
    centralProfile_support p.geometry A chi hc,
    removal_masks_valid p.geometry hg A hsites,
    removal_inside_one p.geometry hg A hsites, ?_⟩, ?_⟩
  · intro x
    exact (removal_profile_cost p.geometry hg A hsites chi hc x).trans
      (mul_le_mul_of_nonneg_right hCmask (centralProfile_mem p.geometry hg A hsites chi hc x).1)
  · have hsum : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (particleSum (j := p.N) (centralProfileV2 p.geometry A chi)) := by
      apply ContDiff.sum
      intro i _
      exact (hs.pow 2).comp (by fun_prop)
    exact hsum.continuous.measurable

end SFLean.Full.W.ACAL25

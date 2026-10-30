module

public import SFLean.W.SGW018.MomentIntegration

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW018
open SFLean.SkeletonB

theorem OneGroupBoundStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.OneGroupBoundStatement S := by
  intro hglue hsix hend henv hnum hjoint hmix hf r K p px lam εmax crec hch hi
  have hgl := hglue hjoint hmix hf r K p px lam εmax crec hch hi
  have h6 := hsix r K p px lam εmax crec hch hi
  have hmom := hend henv hnum r K p px lam εmax crec hch hi
  have hn := hnum r K p px lam εmax crec hch hi
  have hfactor : 0 ≤ SFLean.Surgery.sameGroupFactor εmax crec :=
    div_nonneg (by norm_num) hn.2.2.1.le
  refine ⟨mul_nonneg hfactor hmom.1, ?_⟩
  rcases hi with ⟨hm, _, _, _, h5, _, _, hnumeric⟩
  rcases h5 with ⟨_, hCell, henvmeas, hprob, _, _, _, _, _, _, hList,
    _, hvuln, _⟩
  rcases hm with ⟨_, _, _, _, _, _, hμ, _, hmap, _, hdis, _⟩
  letI := hCell
  letI := hμ
  letI := hprob
  have hbind : S.ν.bind S.cond = S.μ := by
    simpa only [hmap] using hdis.2
  have hε : 0 ≤ 2 * εmax := by
    have := hnumeric.2.2.2.2.2.2.1
    positivity
  have hc : 0 ≤ 2 * crec := mul_nonneg (by norm_num) hn.1.le
  intro a ha
  let F := momentExponent S (S.vulnerable a) (2 * εmax) (2 * crec)
  have hFm : Measurable F :=
    momentExponent_measurable S henvmeas hList _ (hvuln a) _ _
  have hFpos : ∀ z, 0 ≤ F z := momentExponent_nonneg S _ hε hc
  have hsubm : Measurable (fun z => ENNReal.ofReal (Real.exp (F z) - 1)) :=
    (hFm.exp.sub measurable_const).ennreal_ofReal
  have hintegral :
      (∫⁻ e, ∫⁻ x, ∫⁻ Γ, ∫⁻ Γ',
        ENNReal.ofReal (Real.exp (F (x, Γ, Γ')) - 1)
          ∂S.skelLaw ∂S.skelLaw ∂S.cond e ∂S.ν) =
        SFLean.Full.Surgery.environmentMoment S (S.vulnerable a) (2 * εmax) (2 * crec) - 1 := by
    rw [lintegral_disintegration_pair S.μ S.ν S.cond S.skelLaw hbind _ hsubm,
      lintegral_exp_sub_one _ F hFpos]
    rfl
  have hmoment := hmom.2.2.1 a ha
  have hcancel : ENNReal.ofReal (1 + r.Cfin (2 * crec) / K) - 1 =
      ENNReal.ofReal (r.Cfin (2 * crec) / K) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
    congr 1
    ring
  rw [(hgl a ha).2.2]
  calc
    _ ≤ ∫⁻ e, ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec) *
        ∫⁻ x, ∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (Real.exp (F (x, Γ, Γ')) - 1)
          ∂S.skelLaw ∂S.skelLaw ∂S.cond e ∂S.ν := lintegral_mono_ae (h6 a ha)
    _ = ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec) *
        (SFLean.Full.Surgery.environmentMoment S (S.vulnerable a) (2 * εmax) (2 * crec) - 1) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hintegral]
    _ ≤ ENNReal.ofReal (SFLean.Surgery.sameGroupFactor εmax crec) *
        (ENNReal.ofReal (1 + r.Cfin (2 * crec) / K) - 1) :=
      mul_le_mul_right (tsub_le_tsub_right hmoment 1) _
    _ = ENNReal.ofReal (Cstar r εmax crec / K) := by
      rw [hcancel, ← ENNReal.ofReal_mul hfactor]
      congr 1
      unfold Cstar
      ring

end SFLean.Full.W.SGW018

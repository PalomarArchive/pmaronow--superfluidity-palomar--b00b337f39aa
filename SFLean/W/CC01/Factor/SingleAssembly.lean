module

public import SFLean.Full.Contrib.CC01.Factor.SingleFrame
public import SFLean.W.CC01.Factor.LocalAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Full.Contrib.CC01.Factor
open SFLean.Full.W.CC01.Dens (finiteClass)

theorem matchesFrozen_frame_iff (p : Parameters) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) (yz : Cuts p) (ω : Row p → Path) :
    matchesFrozen p (frame p L σ yz ω) τ ↔ agreesOutside p L σ τ := by
  constructor
  · intro h i hi
    exact (h i (σ i) (ω i) (by simp only [frame, ite_eq_right hi])).symm
  · intro h i j η he
    by_cases hi : i ∈ retained p L
    · simp only [frame, ite_eq_left hi] at he
      cases he
    · have heq : (σ i, ω i) = (j,η) := by
        simpa only [frame, ite_eq_right hi, Sum.inr.injEq] using he
      exact (h i hi).symm.trans (congrArg Prod.fst heq)

theorem localFrame_of_singleFrame (hsingle : SingleFrameIdentityStatement) :
    LocalFrameIdentityStatement := by
  intro p hs L σ yz f hfm
  let I := finiteClass (agreesOutside p L) σ
  let H : Equiv.Perm (Row p) → Exposed p → ℝ≥0∞ := fun τ E =>
    ∫⁻ z, f z * fiberWeight p L E z ∂matchingMeasure p E τ
  have hH (τ) : Measurable (H τ) := by
    have hgraph := SFLean.Full.W.CC01.Dens.measurable_graph_family
      (fun E => matchingMeasure p E τ) (SFLean.Full.W.LNX039.measurable_matchingMeasure p τ)
      (fun E => SFLean.Full.W.LNX038.matchingMeasure_finite p E τ)
    have htest : Measurable (fun q : Exposed p × Marked p => f q.2 * fiberWeight p L q.1 q.2) :=
      (hfm.comp measurable_snd).mul (measurable_fiberWeight p hs L)
    convert (Measure.measurable_lintegral htest).comp hgraph using 1
    funext E
    exact (lintegral_map htest measurable_prodMk_left).symm
  have hzero (τ : Equiv.Perm (Row p)) (hτ : τ ∉ I) :
      (∫⁻ E, H τ E ∂frameComponent p L σ yz) = 0 := by
    have hn : ¬ agreesOutside p L σ τ := by simpa only [I, finiteClass,
      Finset.mem_filter, Finset.mem_univ, true_and] using hτ
    have hm (ω : Row p → Path) : matchingMeasure p (frame p L σ yz ω) τ = 0 := by
      rw [matchingMeasure, ite_eq_right (fun h => hn ((matchesFrozen_frame_iff p L σ τ yz ω).mp h))]
    have hfr : Measurable (frame p L σ yz) :=
      (measurable_frame p L σ).comp (measurable_const.prodMk measurable_id)
    rw [frameComponent, lintegral_smul_measure, lintegral_map (hH τ) hfr]
    have hz : (∫⁻ ω, H τ (frame p L σ yz ω) ∂Measure.pi (frozenRow p L σ yz)) = 0 := by
      simp only [H, hm, lintegral_zero_measure, lintegral_zero]
    rw [hz, smul_zero]
  calc
    _ = ∑ τ ∈ I, ∫⁻ E, H τ E ∂frameComponent p L σ yz := by
      apply Finset.sum_congr rfl
      intro τ hτ
      have hagree : agreesOutside p L σ τ := (Finset.mem_filter.mp hτ).2
      exact hsingle p hs L σ τ hagree yz f hfm
    _ = ∑ τ : Equiv.Perm (Row p), ∫⁻ E, H τ E ∂frameComponent p L σ yz := by
      exact Finset.sum_subset (Finset.subset_univ I) (fun τ _ hτ => hzero τ hτ)
    _ = ∫⁻ E, ∑ τ : Equiv.Perm (Row p), H τ E ∂frameComponent p L σ yz :=
      (lintegral_finsetSum Finset.univ (fun τ _ => hH τ)).symm
    _ = _ := by
      apply lintegral_congr
      intro E
      rw [matchingRaw, lintegral_sum_measure, tsum_fintype]

theorem frozenStratumRectangles_of_singleFrame (hsingle : SingleFrameIdentityStatement) :
    FrozenStratumRectanglesStatement :=
  frozenStratumRectangles_of_localFrame (localFrame_of_singleFrame hsingle)

theorem referenceFactorization_of_singleFrame (hsingle : SingleFrameIdentityStatement) :
    SFLean.Full.NCRI.Local.ReferenceFactorizationStatement :=
  referenceFactorization_of_frozenStrata (frozenStratumRectangles_of_singleFrame hsingle)

end SFLean.Full.W.CC01.Factor

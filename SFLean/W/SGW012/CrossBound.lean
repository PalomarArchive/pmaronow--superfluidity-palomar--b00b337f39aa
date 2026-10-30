module

public import SFLean.W.SGW012.CrossEndpoint
public import SFLean.W.SGW012.CrossTransport

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW012
open SFLean.SkeletonB SFLean.Full.Surgery

theorem cross_envelope_measurable (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (h5 : H5 S r K) (a b : ℕ) :
    Measurable (fun z : S.X × (S.Skel × S.Skel) =>
      crossEnvelope S r.Cch a b z.2 z.1) := by
  exact ((cross_statistic_measurable S r K h5 _
    (bad_union_measurable S r K h5 a b) r.Cch).const_mul _).exp.sub_const 1

theorem cross_envelope_nonnegative (S : SurgeryModel) (C : ℝ) (hC : 0 ≤ C)
    (a b : ℕ) (s : S.Skel × S.Skel) (x : S.X) :
    0 ≤ crossEnvelope S C a b s x := by
  apply sub_nonneg.mpr
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg (by positivity)
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (Nat.cast_nonneg _)))

theorem CrossBoundStatement_holds (S : SurgeryModel) : CrossBoundStatement S := by
  intro hfub hfib hend hpair hmom henv hnum hfixed
    r K p px lam εmax crec hch hi a ha b hb hab
  have hm := hi.1
  have h5 := hi.2.2.2.2.1
  letI : IsProbabilityMeasure S.ν := hm.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.μ := hm.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.skelLaw := h5.2.2.2.1
  letI : IsMarkovKernel S.cond := hm.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcross,_,_,heq⟩ :=
    hfub r K p px lam εmax crec hch hi a ha b hb hab
  obtain ⟨henvi,hbound⟩ := hend hmom henv hnum hfixed
    r K p px lam εmax crec hch hi a ha b hb hab
  have hfiber := hfib hpair hfixed hnum
    r K p px lam εmax crec hch hi a ha b hb hab
  have henv0 := fun z : S.X × (S.Skel × S.Skel) =>
    cross_envelope_nonnegative S r.Cch hch a b z.2 z.1
  obtain ⟨hout,htransport⟩ := nonnegative_envelope_disintegration S hm inferInstance
    (fun z => crossEnvelope S r.Cch a b z.2 z.1)
    (cross_envelope_measurable S r K h5 a b) henv0 henvi
  refine ⟨hcross, ?_⟩
  calc
    _ = ∫ z, ∫ x, FiberCrossProduct S a b z.2 x ∂S.cond z.1
        ∂(S.ν.prod (S.skelLaw.prod S.skelLaw)) := heq
    _ ≤ ∫ z, ∫ x, crossEnvelope S r.Cch a b z.2 x ∂S.cond z.1
        ∂(S.ν.prod (S.skelLaw.prod S.skelLaw)) := by
      apply integral_le_nonnegative_majorant _ _ _ hout
      · intro z
        exact integral_nonneg fun x => cross_envelope_nonnegative S r.Cch hch a b z.2 x
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfiber] with z hz
        exact (hz z.2).2
    _ = ∫ z, crossEnvelope S r.Cch a b z.2 z.1
        ∂(S.μ.prod (S.skelLaw.prod S.skelLaw)) := htransport
    _ ≤ _ := hbound

end SFLean.Full.W.SGW012

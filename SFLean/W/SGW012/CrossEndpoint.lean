module

public import SFLean.Full.Surgery.GlobalNodes
public import SFLean.Proofs.Surgery.A12
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW012
open SFLean.SkeletonB SFLean.Full.Surgery

set_option maxHeartbeats 800000 in
theorem cross_statistic_measurable (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (h5 : H5 S r K) (V : S.X → Finset S.Cell) (hV : Measurable V) (C : ℝ) :
    Measurable (fun z : S.X × (S.Skel × S.Skel) =>
      (SFLean.Surgery.encounter S.geom S.cmp.R
        (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) : ℝ) +
      C * SFLean.Surgery.Astar S.router S.cmp.Rc (V z.1) z.2.1 z.2.2) := by
  rcases h5 with ⟨_,hcount,henv,_,_,_,_,_,_,_,hlist,_⟩
  letI : Countable S.Cell := hcount
  letI : MeasurableSpace (List S.Cell) := ⊤
  haveI : MeasurableSingletonClass (Finset S.Cell) := by
    constructor
    intro v
    rw [henv]
    trivial
  have hl : Measurable S.router.skelCells := measurable_to_countable' hlist
  let R : SFLean.Surgery.RouteMap S.geom (List S.Cell) := ⟨fun _ _ => none, id⟩
  have hf : Measurable (fun z : Finset S.Cell × (List S.Cell × List S.Cell) =>
      (SFLean.Surgery.encounter S.geom S.cmp.R z.2.1 z.2.2 : ℝ) +
      C * SFLean.Surgery.Astar R S.cmp.Rc z.1 z.2.1 z.2.2) :=
    measurable_of_countable _
  exact hf.comp ((hV.comp measurable_fst).prodMk
    ((hl.comp (measurable_fst.comp measurable_snd)).prodMk
      (hl.comp (measurable_snd.comp measurable_snd))))

theorem bad_union_measurable (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (h5 : H5 S r K) (a b : ℕ) : Measurable (fun x => S.bad a x ∪ S.bad b x) := by
  have henv := h5.2.2.1
  have hbad := h5.2.2.2.2.2.2.2.2.2.2.2.1
  letI : Countable S.Cell := h5.2.1
  haveI : MeasurableSingletonClass (Finset S.Cell) := by
    constructor
    intro v
    rw [henv]
    trivial
  have hu : Measurable (fun z : Finset S.Cell × Finset S.Cell => z.1 ∪ z.2) := by
    exact measurable_of_countable _
  exact hu.comp ((hbad a).prodMk (hbad b))

theorem CrossEndpointStatement_holds (S : SurgeryModel) : CrossEndpointStatement S := by
  intro hmom henv hnum _ r K p px lam εmax crec hch hi a ha b hb hab
  have hm := hi.1
  have h5 := hi.2.2.2.2.1
  have hn := hi.2.2.2.2.2.2.2
  letI : IsProbabilityMeasure S.μ := hm.2.2.2.2.2.2.1
  letI : IsProbabilityMeasure S.skelLaw := h5.2.2.2.1
  let μ := S.μ.prod (S.skelLaw.prod S.skelLaw)
  let X : S.X × (S.Skel × S.Skel) → ℝ := fun z =>
    (SFLean.Surgery.encounter S.geom S.cmp.R
      (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) : ℝ) +
    r.Cch * SFLean.Surgery.Astar S.router S.cmp.Rc
      (S.bad a z.1 ∪ S.bad b z.1) z.2.1 z.2.2
  have hX : Measurable X := cross_statistic_measurable S r K h5 _
    (bad_union_measurable S r K h5 a b) _
  have hθ := (hnum r K p px lam εmax crec hch hi).2.2.2.1.1
  have hθsmall : 8 * (S.cmp.ηloc : ℝ) ≤ SFLean.Surgery.thetaCross r.κ r.Cch :=
    hn.2.2.2.2.2.2.2.2.2.2.2.2
  have hmom' := (hmom henv hnum r K p px lam εmax crec hch hi).2.2.2
    a ha b hb hab
  have hep : SFLean.Surgery.H5dInstanceStatement μ X
      (SFLean.Surgery.thetaCross r.κ r.Cch)
      (r.Cfin (SFLean.Surgery.cCross r.κ r.Cch) / K) := by
    simpa only [SFLean.Surgery.H5dInstanceStatement, μ, X, environmentMoment,
      SFLean.Surgery.cCross, mul_add, mul_assoc] using hmom'
  obtain ⟨hfin,hbound⟩ := SFLean.Surgery.node_a12 _ μ inferInstance X
    (SFLean.Surgery.thetaCross r.κ r.Cch)
    (r.Cfin (SFLean.Surgery.cCross r.κ r.Cch) / K)
    (8 * (S.cmp.ηloc : ℝ)) hX hθ (by positivity) hθsmall hep
  have hexp : Integrable (fun z => Real.exp (8 * (S.cmp.ηloc : ℝ) * X z)) μ := by
    exact (lintegral_ofReal_ne_top_iff_integrable (hX.const_mul _).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)).1 hfin
  have hi' : Integrable (fun z => Real.exp (8 * (S.cmp.ηloc : ℝ) * X z) - 1) μ :=
    hexp.sub (integrable_const 1)
  refine ⟨hi', ?_⟩
  have hb' : (∫ z, Real.exp (8 * (S.cmp.ηloc : ℝ) * X z) ∂μ) ≤
      1 + (8 * (S.cmp.ηloc : ℝ) / SFLean.Surgery.thetaCross r.κ r.Cch) *
        (r.Cfin (SFLean.Surgery.cCross r.κ r.Cch) / K) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hexp
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)] at hbound
    have hc := (hmom henv hnum r K p px lam εmax crec hch hi).2.1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
  change (∫ z, Real.exp (8 * (S.cmp.ηloc : ℝ) * X z) - 1 ∂μ) ≤ _
  rw [integral_sub hexp (integrable_const 1), integral_const, probReal_univ, one_smul]
  have halg : (8 * (S.cmp.ηloc : ℝ) / SFLean.Surgery.thetaCross r.κ r.Cch) *
      (r.Cfin (SFLean.Surgery.cCross r.κ r.Cch) / K) =
      Ccross r * (S.cmp.ηloc : ℝ) / K := by
    unfold Ccross
    ring
  linarith

end SFLean.Full.W.SGW012

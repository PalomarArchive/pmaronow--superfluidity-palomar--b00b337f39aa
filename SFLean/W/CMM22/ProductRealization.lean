module

public import SFLean.Full.Contrib.CMM.OperatorLeaves
public import SFLean.W.CMM22.Operators
public import SFLean.W.AMM22.Geometry
public import SFLean.W.AMM22.PowerTrace
public import SFLean.W.SDX026.Expansion
public import SFLean.W.SDX036.DirectSumHeat

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Thermal.Sandwich SFLean.Full.Contrib.CMM

namespace SFLean.Full.W.CMM22

/-- The native kernels have positive reducing realizations with finite conjugate powers. -/
theorem ProductRealizationStatement_holds :
    SFLean.Full.Contrib.CMM.ProductRealizationStatement := by
  intro a ha M hM D hD hsector I J _ _ K₀ K L h₀ hK G
  let β := Thermal.Slab.beta a.q
  let δ := Thermal.Slab.delta a.q
  let i := originalInclusion a
  let Hc := SDX035.finiteSumHamiltonian D.K
  have hB := AMM22.path_colorBounds a ha
  have hperm : PermutationInvariantLaw a.geometry :=
    AMM22.positionLaw_permutation a.q.geometry a.q.N
  have hδ : 0 < δ := F2SAN005.valid_delta_pos a ha
  have hδβ : δ < β := ha.2.1.2.2.2.2.2.2.2.2
  have hu : 0 < β-δ := sub_pos.mpr hδβ
  have hpq := slabExponents β δ hδ hδβ
  have hHc : HeatRegular Hc := SDX035.finiteSumHamiltonian_heatRegular D.K hD.1
  let : SFinite a.geometry.law := F2SAN006.positionLaw_sfinite a.q.geometry a.q.N
  let : SFinite a.law := AMM22.path_law_sfinite a
  obtain ⟨B, hcount, ⟨b⟩⟩ := AMM22.path_l2_basis a
  let T₀ := i.toContinuousLinearMap.comp
    ((heat K₀ (β-δ)).comp i.toContinuousLinearMap.adjoint)
  let T₁ := M.labelled.adjoint.comp ((heat Hc δ).comp M.labelled)
  have hif (f : Original a) : i.toContinuousLinearMap.adjoint (i f) = f := by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      one_apply_eq_self] using
        congrArg (fun T : Original a →L[ℂ] Original a => T f) i.adjoint_comp_self
  have hT₀ : T₀.IsPositive :=
    (SDX007.heat_positive K₀ hu).conj_adjoint i.toContinuousLinearMap
  have hT₁ : T₁.IsPositive :=
    (SDX007.heat_positive Hc hδ).adjoint_conj M.labelled
  have hT₀p : FinitePowerTrace b T₀ (β/(β-δ)) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      AMM22.heat_pullback_finitePowerTrace b K₀ h₀.1
        i.toContinuousLinearMap.adjoint hu hpq.1
  have hT₁q : FinitePowerTrace b T₁ (β/δ) :=
    AMM22.heat_pullback_finitePowerTrace b Hc hHc M.labelled hδ hpq.2.1
  have hi₀ : i.toContinuousLinearMap.comp (heat K₀ (β-δ)) =
      T₀.comp i.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro f
    change i (heat K₀ (β-δ) f) =
      i (heat K₀ (β-δ) (i.toContinuousLinearMap.adjoint (i f)))
    rw [hif]
  have hi₁ : i.toContinuousLinearMap.comp
      (M.V.adjoint.comp ((heat K δ).comp M.V)) = T₁.comp i.toContinuousLinearMap :=
    labelled_tested_intertwining a M hM hB hperm D hD K hK hδ
  have hc₀ : T₀.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp T₀ :=
    AMM22.reducing_of_intertwining i T₀ (heat K₀ (β-δ)) hT₀.isSymmetric
      (SDX007.heat_positive K₀ hu).isSymmetric hi₀
  have hc₁ : T₁.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp T₁ :=
    AMM22.reducing_of_intertwining i T₁ (M.V.adjoint.comp ((heat K δ).comp M.V))
      hT₁.isSymmetric ((SDX007.heat_positive K hδ).adjoint_conj M.V).isSymmetric hi₁
  have hAP : T₀ * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) = T₀ := by
    apply ContinuousLinearMap.ext
    intro f
    change i (heat K₀ (β-δ) (i.toContinuousLinearMap.adjoint
      (i (i.toContinuousLinearMap.adjoint f)))) =
      i (heat K₀ (β-δ) (i.toContinuousLinearMap.adjoint f))
    rw [hif]
  have houter : RealKernelRepresents a.law
      (T₀ * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) a.outer := by
    rw [hAP]
    exact h₀.2 (β-δ) hu
  have hforms : SectorFormRealization a.geometry Hc D.K :=
    ⟨SDX035.finiteSumHamiltonian_domain D.K,
      fun _ hf _ hg => SDX035.finiteSumHamiltonian_pair D.K hf hg⟩
  have hcolored : RealKernelRepresents a.law T₁ a.colored :=
    SDX026.ColorKernelExpansionStatement_holds a.geometry Hc D.K M.labelled δ
      (a.sector δ) inferInstance hB hM.1 hδ hforms hHc hD.1
      (SDX036.DirectSumHeatStatement_holds a.geometry Hc D.K) hsector
  exact ⟨B, hcount, inferInstance, b, T₀, T₁,
    hpq, hT₀, hT₁, hT₀p, hT₁q, hi₀, hi₁, hc₀, hc₁, houter, hcolored⟩

end SFLean.Full.W.CMM22

module

public import SFLean.W.AMM22.Geometry
public import SFLean.W.AMM22.PowerTrace
public import SFLean.W.AMM22.Operators
public import SFLean.W.SDX026.Expansion
public import SFLean.W.SDX036.DirectSumHeat

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Thermal.Sandwich SFLean.Full.Contrib.AMM

namespace SFLean.Full.W.AMM22

/-- The fixed native kernels have positive reducing realizations with finite conjugate powers. -/
theorem ProductRealizationStatement_holds :
    SFLean.Full.Contrib.AMM.ProductRealizationStatement := by
  intro a ha M hM D hD hsector I J _ _ K₀ K L h₀ hK G
  let β := SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q)
  let δ := SFLean.Full.Thermal.Slab.delta (SFLean.Full.Contrib.SUPT.native a.q)
  let i := originalInclusion a
  let Hc := SFLean.Full.W.SDX035.finiteSumHamiltonian D.K
  have hP := ha.2.2
  have hB := path_colorBounds a.pathJob hP
  have hperm : PermutationInvariantLaw a.pathJob.geometry :=
    positionLaw_permutation a.pathJob.q.geometry a.pathJob.q.N
  have hδ : 0 < δ := SFLean.Full.W.F2SAN005.valid_delta_pos a.pathJob hP
  have hδβ : δ < β := hP.2.1.2.2.2.2.2.2.2.2
  have hu : 0 < β-δ := sub_pos.mpr hδβ
  have hpq := slabExponents β δ hδ hδβ
  have hHc : HeatRegular Hc :=
    SFLean.Full.W.SDX035.finiteSumHamiltonian_heatRegular D.K hD.1
  let : SFinite a.pathJob.geometry.law :=
    SFLean.Full.W.F2SAN006.positionLaw_sfinite a.pathJob.q.geometry a.pathJob.q.N
  let : SFinite a.pathJob.law := path_law_sfinite a.pathJob
  obtain ⟨B, hcount, ⟨b⟩⟩ := path_l2_basis a.pathJob
  let T₀ := i.toContinuousLinearMap.comp
    ((heat K₀ (β-δ)).comp i.toContinuousLinearMap.adjoint)
  let T₁ := M.labelled.adjoint.comp ((heat Hc δ).comp M.labelled)
  have hif (f : Original a) : i.toContinuousLinearMap.adjoint (i f) = f := by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      one_apply_eq_self] using
        congrArg (fun T : Original a →L[ℂ] Original a => T f) i.adjoint_comp_self
  have hT₀ : T₀.IsPositive :=
    (SFLean.Full.W.SDX007.heat_positive K₀ hu).conj_adjoint i.toContinuousLinearMap
  have hT₁ : T₁.IsPositive :=
    (SFLean.Full.W.SDX007.heat_positive Hc hδ).adjoint_conj M.labelled
  have hT₀p : FinitePowerTrace b T₀ (β/(β-δ)) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      heat_pullback_finitePowerTrace b K₀ h₀.1 i.toContinuousLinearMap.adjoint hu hpq.1
  have hT₁q : FinitePowerTrace b T₁ (β/δ) :=
    heat_pullback_finitePowerTrace b Hc hHc M.labelled hδ hpq.2.1
  have hi₀ : i.toContinuousLinearMap.comp (heat K₀ (β-δ)) =
      T₀.comp i.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro f
    change i (heat K₀ (β-δ) f) = i (heat K₀ (β-δ) (i.toContinuousLinearMap.adjoint (i f)))
    rw [hif]
  have hi₁ : i.toContinuousLinearMap.comp
      (M.V.adjoint.comp ((heat K δ).comp M.V)) = T₁.comp i.toContinuousLinearMap :=
    labelled_tested_intertwining a M hM hB hperm D hD K hK hδ
  have hc₀ : T₀.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp T₀ :=
    reducing_of_intertwining i T₀ (heat K₀ (β-δ)) hT₀.isSymmetric
      (SFLean.Full.W.SDX007.heat_positive K₀ hu).isSymmetric hi₀
  have hc₁ : T₁.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp T₁ :=
    reducing_of_intertwining i T₁ (M.V.adjoint.comp ((heat K δ).comp M.V))
      hT₁.isSymmetric ((SFLean.Full.W.SDX007.heat_positive K hδ).adjoint_conj M.V).isSymmetric hi₁
  have hAP : T₀ * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) = T₀ := by
    apply ContinuousLinearMap.ext
    intro f
    change i (heat K₀ (β-δ) (i.toContinuousLinearMap.adjoint
      (i (i.toContinuousLinearMap.adjoint f)))) =
      i (heat K₀ (β-δ) (i.toContinuousLinearMap.adjoint f))
    rw [hif]
  have houter : RealKernelRepresents a.pathJob.law
      (T₀ * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) a.pathJob.outer := by
    rw [hAP]
    exact h₀.2 (β-δ) hu
  have hforms : SectorFormRealization a.pathJob.geometry Hc D.K :=
    ⟨SFLean.Full.W.SDX035.finiteSumHamiltonian_domain D.K,
      fun _ hf _ hg => SFLean.Full.W.SDX035.finiteSumHamiltonian_pair D.K hf hg⟩
  have hcolored : RealKernelRepresents a.pathJob.law T₁ a.pathJob.colored :=
    SFLean.Full.W.SDX026.ColorKernelExpansionStatement_holds a.pathJob.geometry Hc D.K
      M.labelled δ (a.pathJob.sector δ) inferInstance hB hM.1 hδ hforms hHc hD.1
      (SFLean.Full.W.SDX036.DirectSumHeatStatement_holds a.pathJob.geometry Hc D.K) hsector
  exact ⟨B, hcount, inferInstance, b, T₀, T₁,
    hpq, hT₀, hT₁, hT₀p, hT₁q, hi₀, hi₁, hc₀, hc₁, houter, hcolored⟩

end SFLean.Full.W.AMM22

module

public import SFLean.W.F2SAN001.Forms
public import SFLean.Full.Operators.Fix.Reuse.OPW056.ShiftedPairBound
public import SFLean.Full.Operators.Fix.Reuse.OPW057.WeakSolve
public import SFLean.Full.Operators.Fix.Reuse.OPW058.Regularity
public import SFLean.Full.Operators.Fix.Reuse.OPW059.ResolventInverse
public import SFLean.Full.Operators.Fix.Reuse.OPW060.WeakResolventCompact

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology

namespace SFLean.Full.W.F2SAN001
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Operators SFLean.Full.Operators.Fix.Reuse

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {N C d : ℕ}

theorem sectorFormRepresentation_of_injective
    (B : ColorGeometry X N C) (R : FlatCharts X d)
    (c₁ : ℝ) (hc : 1 ≤ c₁) (σ : Assignment N C)
    (hi : Set.InjOn (fun u : SectorJet (d := d) B σ => u none)
      (closure (sectorSmoothCore B R σ))) :
    HasSelfAdjointOperator (closure (sectorSmoothCore B R σ)) (sectorJetPair B c₁ σ) ∧
      (HasCompactFormEmbedding (closure (sectorSmoothCore B R σ)) →
        HasCompactResolvent (closure (sectorSmoothCore B R σ)) (sectorJetPair B c₁ σ)) := by
  exact formRepresentation OPW056.ShiftedPairBoundStatement_holds
    OPW057.CoerciveWeakSolveStatement_holds OPW058.WeakResolventRegularityStatement_holds
    OPW059.WeakResolventInverseStatement_holds OPW060.WeakResolventCompactStatement_holds
    (closure (sectorSmoothCore B R σ)) (sectorJetValue B c₁ σ) (sectorJetPair B c₁ σ)
    (sectorClosedForm_of_injective B R c₁ hc σ hi)
    (sectorJetPair_laws B c₁ σ _)

end SFLean.Full.W.F2SAN001

module

public import SFLean.Full.Slabs.Refinements
public import SFLean.Full.Slabs.Thermal

@[expose] public section

/-! Leaf interfaces to the path foundations. These are proof tasks, never
thermal-supply premises. The domains are arbitrary bounded open containers.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

def BridgeFamilyMeasurableStatement : Prop := Physical fun N X _ _ G =>
  ∀ s : Duration, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2)
def FreeBridgeBoundStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ s : Duration, ∃ C : NNReal, ∀ Y Z, G.bridge s Y Z univ ≤ C
def FiniteCutMeasureStatement : Prop := Physical fun _ _ _ _ G => IsFiniteMeasure (cutMeasure G)
def NormalizerPositiveStatement : Prop := Physical fun _ _ _ _ G => ∀ β : Duration, G.Z β ≠ 0
def NormalizerFiniteStatement : Prop := Physical fun _ _ _ _ G => ∀ β : Duration, G.Z β ≠ ⊤
def RawSlabMeasurableNodeStatement : Prop :=
  DomainMeasurableStatement → BridgeFamilyMeasurableStatement → RawSlabMeasurableStatement
def RawSlabFiniteNodeStatement : Prop := FreeBridgeBoundStatement → RawSlabFiniteStatement
def NormalizerPositiveNodeStatement : Prop :=
  DomainMeasurableStatement → BridgeSmallBallStatement → NormalizerPositiveStatement
def NormalizerFiniteNodeStatement : Prop :=
  FreeBridgeBoundStatement → FiniteCutMeasureStatement → DiagonalTraceStatement → NormalizerFiniteStatement
def NormalizerNodeStatement : Prop :=
  NormalizerPositiveStatement → NormalizerFiniteStatement → NormalizerStatement

def CatCompatibleMeasurableStatement : Prop := Physical fun N X _ _ _ =>
  ∀ (β δ : Duration), MeasurableSet {w : Decomposed N X β δ | Compatible β δ w}
def CatEvaluationMeasurableStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val → ∀ t : Time, Measurable (fun w => catPath G β δ w t)
def BinaryCatMeasurableStatement : Prop := Physical fun N X _ _ G =>
  ∀ s t : Duration, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2)
def CatEvaluationNodeStatement : Prop :=
  ScheduleStatement → CatGluingStatement → CatCompatibleMeasurableStatement → CatEvaluationMeasurableStatement
def CatMeasurableNodeStatement : Prop := CatEvaluationMeasurableStatement → CatMeasurableStatement
def EndpointSupportNodeStatement : Prop :=
  EuclideanEndpointStatement → RawSlabMeasurableStatement → RawSlabFiniteStatement → EndpointSupportStatement

/-- The endpoint reindexing step of Lemma 8.2, prior to integrating paths. -/
def SlotRelabelPathLawStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    (oneSlabLaw G β δ).map pathFamily =
      (G.Z β)⁻¹ • G.spatial.bind (fun Y => G.spatial.bind (fun Z =>
        kernelMass G (complementDuration β δ) (Z,Y) • (G.bridge δ Y Z).restrict G.survival))
def BridgeMixtureWeightStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val →
    (G.Z β)⁻¹ • G.spatial.bind (fun Y => G.spatial.bind (fun Z =>
      kernelMass G (complementDuration β δ) (Z,Y) • (G.bridge δ Y Z).restrict G.survival)) =
        thermalPathLaw G β δ
def OrdinaryPathMarginalNodeStatement : Prop :=
  SlotRelabelPathLawStatement → BridgeMixtureWeightStatement → OrdinaryPathMarginalStatement
def SlotRelabelNodeStatement : Prop :=
  RawSlabMeasurableStatement → KernelSymmetryStatement → PermutationLebesgueStatement → SlotRelabelPathLawStatement
def PurifiedMarginalNodeStatement : Prop :=
  ThermalWeightsMeasurableStatement → KernelCompositionStatement → KernelSymmetryStatement →
    PurifiedPathMarginalStatement

theorem assemble_ordinary_marginal (hslot : SlotRelabelPathLawStatement)
    (hweight : BridgeMixtureWeightStatement) : OrdinaryPathMarginalStatement := by
  constructor
  · intro N L a hs β δ hlt
    exact (hslot.1 N L a hs β δ hlt).trans (hweight.1 N L a hs β δ hlt)
  · intro N L a Ω x₀ hs β δ hlt
    exact (hslot.2 N L a Ω x₀ hs β δ hlt).trans (hweight.2 N L a Ω x₀ hs β δ hlt)

end SFLean.Full.Slabs

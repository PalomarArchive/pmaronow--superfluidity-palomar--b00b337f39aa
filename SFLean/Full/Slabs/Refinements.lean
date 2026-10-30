module

public import SFLean.Full.Slabs.LawNodes
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

/-! Second-level law nodes. Each implication is a writer task with its
prerequisites visible; the leaves name concrete integrals and pushforwards.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def binaryJoins (s t : Duration) (d e : Slab N X) (x : SlabPath N X) : Prop :=
  (∀ u : Time, x (prefixTime s t u) = d.2 u) ∧
    (∀ (u : Time) (i : Fin N), x (suffixTime s t u) i = e.2 u (d.1.val i))
def binaryCat (G : Gas N X) (s t : Duration) (d e : Slab N X) : Slab N X := by
  classical
  exact (⟨fun i => e.1.val (d.1.val i), e.1.property.comp d.1.property⟩,
    if h : ∃ x, binaryJoins s t d e x then h.choose
    else ContinuousMap.const Time (fun _ => G.point))

def KernelSymmetryStatement : Prop := Physical fun N _ _ _ G =>
  ∀ (s : Duration) (Y Z) (π : Equiv.Perm (Fin N)),
    kernelMass G s (Y,Z) = kernelMass G s (Z,Y) ∧
    kernelMass G s (Y, fun i => Z (π i)) = kernelMass G s (Y,Z)
def KernelCompositionStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (s t : Duration) (Y Z), Y ∈ G.configurations → Z ∈ G.configurations →
    (∫⁻ U, kernelMass G s (Y,U) * kernelMass G t (U,Z) ∂cutMeasure G) =
      kernelMass G (addDuration s t) (Y,Z)
def DiagonalTraceStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ β : Duration, (∫⁻ Y, kernelMass G β (Y,Y) ∂cutMeasure G) = G.Z β
def BoseBridgeFormulaStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ β : Duration, G.law β = (G.Z β)⁻¹ •
    (cutMeasure G).bind (fun Y => rawSlab G β (Y,Y))
def PermutationLebesgueStatement : Prop := Physical fun N _ _ _ G =>
  ∀ π : Equiv.Perm (Fin N),
    MeasurePreserving (fun Y i => Y (π i)) (cutMeasure G) (cutMeasure G)

/-- Free bridges first: no killing or permutation averaging is hidden here. -/
def FreeBinaryBridgeStatement : Prop := Physical fun N _ _ _ G =>
  ∀ (s t : Duration) (Y Z), Y ∈ G.configurations → Z ∈ G.configurations →
    ((G.spatial.bind (fun U => ((G.bridge s Y U).prod (G.bridge t U Z)).map
      (fun p => binaryCat G s t (identityCode N,p.1) (identityCode N,p.2)))).map Prod.snd) =
      G.bridge (addDuration s t) Y Z
def KillingConcatenationStatement : Prop := Physical fun N _ _ _ G =>
  ∀ (s t : Duration) (Y Z), Y ∈ G.configurations → Z ∈ G.configurations →
    ∀ᵐ p ∂G.spatial.bind (fun U => (G.bridge s Y U).prod (G.bridge t U Z)),
      (binaryCat G s t (identityCode N,p.1) (identityCode N,p.2)).2 ∈ G.survival ↔
        p.1 ∈ G.survival ∧ p.2 ∈ G.survival
def TwoSlabLawStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (s t : Duration) (Y Z), Y ∈ G.configurations → Z ∈ G.configurations →
    (cutMeasure G).bind (fun U =>
      ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map
        (fun p => binaryCat G s t p.1 p.2)) = rawSlab G (addDuration s t) (Y,Z)
def PermutationFactorizationStatement : Prop :=
  ∀ (N J : ℕ), 1 ≤ J → ∀ π : Equiv.Perm (Fin N),
    (Finset.univ.filter (fun p : Fin J → Equiv.Perm (Fin N) =>
      (List.ofFn p).foldl (fun σ τ => τ * σ) 1 = π)).card = N.factorial ^ (J-1)

def EverySlabMarginalStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val → ∀ j : Fin (slabCount β δ),
    (slabDuration β δ j).val < β.val →
    (decomposedLaw G β δ).map (fun w => (adjacentCuts β δ j w.1, w.2 j)) =
      oneSlabLaw G β (slabDuration β δ j)

def NormalizeKernelNodeStatement : Prop :=
  RawSlabMeasurableStatement → RawSlabFiniteStatement → SlabKernelStatement
def CyclicIntegralNodeStatement : Prop :=
  ScheduleStatement → RawSlabMeasurableStatement → RawSlabFiniteStatement →
    KernelCompositionStatement → DiagonalTraceStatement → NormalizerStatement → CutDensityIntegralStatement
def CutProjectionNodeStatement : Prop :=
  RawSlabMeasurableStatement → RawSlabFiniteStatement → CutProjectionStatement
def NullCutsNodeStatement : Prop :=
  RawSlabMeasurableStatement → RawSlabFiniteStatement → CutDensityIntegralStatement → NullCutsStatement
def ProductScalingNodeStatement : Prop :=
  RawSlabMeasurableStatement → RawSlabFiniteStatement → NormalizerStatement →
    NullCutsStatement → ProductDisintegrationStatement
def ProbabilityNodeStatement : Prop :=
  CutDensityIntegralStatement → CutProjectionStatement → DecomposedProbabilityStatement
def PairProjectionNodeStatement : Prop :=
  ScheduleStatement → SlabKernelStatement → ProductDisintegrationStatement → PairFactorizationStatement
def TwoSlabNodeStatement : Prop :=
  RawSlabMeasurableStatement → RawSlabFiniteStatement → FreeBinaryBridgeStatement →
    KillingConcatenationStatement → PermutationLebesgueStatement → TwoSlabLawStatement
def CatIterationNodeStatement : Prop :=
  ScheduleStatement → CatGluingStatement → EndpointSupportStatement → CatMeasurableStatement →
    TwoSlabLawStatement → PermutationFactorizationStatement → BoseBridgeFormulaStatement → CatLawStatement
def MarginalIntegrationNodeStatement : Prop :=
  ScheduleStatement → RawSlabMeasurableStatement → RawSlabFiniteStatement →
    KernelCompositionStatement → KernelSymmetryStatement → EverySlabMarginalStatement

end SFLean.Full.Slabs

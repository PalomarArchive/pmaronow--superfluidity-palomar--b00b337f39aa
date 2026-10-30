module

public import SFLean.Full.Slabs.Concatenation

@[expose] public section

/-! Closed nodes for Proposition 3.17(1)–(4), P:1583–1602.
Physical closes every formula over the explicit torus and container constructors.
Statements are proof tasks, including all analytic foundations.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ProbabilityTheory
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

def RawSlabMeasurableStatement : Prop := Physical fun _ _ _ _ G =>
  MeasurableSet G.configurations ∧ MeasurableSet G.survival ∧
    ∀ s : Duration, Measurable (rawSlab G s) ∧ Measurable (kernelMass G s)
def RawSlabFiniteStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (s : Duration) (c), kernelMass G s c ≠ ⊤
def NormalizerStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ β : Duration, G.Z β ≠ 0 ∧ G.Z β ≠ ⊤ ∧ IsProbabilityMeasure (G.law β)
def SlabKernelStatement : Prop := Physical fun _ _ _ _ G =>
  SlabKernelMeasurable G ∧ ∀ (s : Duration) (c), IsProbabilityMeasure (slabLaw G s c)
def CutDensityIntegralStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val →
    Measurable (cutDensity G β δ) ∧ ∫⁻ c, cutDensity G β δ c ∂cutBase G β δ = 1
def CutProjectionStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val →
    (decomposedLaw G β δ).map Prod.fst = cutLaw G β δ
def NullCutsStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val →
    (cutLaw G β δ) {c | ∃ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c) = 0} = 0
def ProductDisintegrationStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val →
    decomposedLaw G β δ = (cutLaw G β δ).bind (fun c =>
      (conditionalProduct G β δ c).map (fun p => (c,p)))
def DecomposedProbabilityStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val → IsProbabilityMeasure (decomposedLaw G β δ)
def OneSlabProbabilityStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val → IsProbabilityMeasure (oneSlabLaw G β δ)
def FullSlabMarginalStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val < β.val → ∀ j : Fin (fullCount β δ),
    (decomposedLaw G β δ).map (fun w => (fullCuts β δ j w.1, fullPiece β δ j w)) =
      oneSlabLaw G β δ

/-- Three exact pair laws consumed by frozen L2, including the remainder. -/
def PairFactorizationStatement : Prop := Physical fun N X _ _ G =>
  ∀ (hm : SlabKernelMeasurable G) (β δ : Duration), δ.val < β.val →
    ∀ hc : ∀ j : Fin (fullCount β δ), Measurable (fullCuts (N := N) (X := X) β δ j),
    let P := decomposedLaw G β δ
    let ν := conditionalKernel G hm δ
    (∀ j, P.map (fun w => (w.1, fullPiece β δ j w)) =
      P.map Prod.fst ⊗ₘ ν.comap (fullCuts β δ j) (hc j)) ∧
    (∀ j k, j ≠ k → P.map (fun w => ((w.1, fullPiece β δ k w), fullPiece β δ j w)) =
      P.map (fun w => (w.1, fullPiece β δ k w)) ⊗ₘ
        (ν.comap (fullCuts β δ j) (hc j)).prodMkRight (Slab N X)) ∧
    (∀ j, P.map (fun w => ((w.1, remainderPiece β δ w), fullPiece β δ j w)) =
      P.map (fun w => (w.1, remainderPiece β δ w)) ⊗ₘ
        (ν.comap (fullCuts β δ j) (hc j)).prodMkRight ((Unit ⊕ Slab N X)))

end SFLean.Full.Slabs

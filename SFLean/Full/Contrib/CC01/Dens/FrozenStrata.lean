module

public import SFLean.Full.Contrib.CC01.Dens.Residuals
public import SFLean.W.CC01.Dens.FrozenClasses
public import SFLean.W.CC01.Dens.AllocationWeights
public import SFLean.W.F2LTO020.SlabMoments

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus
open SFLean.Full.W.CC01.Dens

/-- The original normalized slab contribution of one full permutation. -/
def permutationSlab (p : SlabParams) (π : Equiv.Perm (Row p)) : Measure (SlabSample p) :=
  ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ •
    ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind
      (SFLean.Full.W.F2LTO020.slabComponent p π)

/-- The actual allocation atom, before the hidden permutation is removed. -/
def allocationComponent (p : SlabParams) (L : Allocation p)
    (π : Equiv.Perm (Row p)) : Measure (Marked p) :=
  ((permutationSlab p π).withDensity (fun s => allocationWeight p s L)).map
    (fun s => (s, L))

/-- A fixed ordered allocation and frozen injection; its hidden matchings are summed. -/
def frozenStratum (p : SlabParams) (L : Allocation p)
    (σ : Equiv.Perm (Row p)) : Measure (Marked p) :=
  ((finiteClass (agreesOutside p L) σ).card : ℝ≥0∞)⁻¹ •
    ∑ τ ∈ finiteClass (agreesOutside p L) σ, allocationComponent p L τ

/-- The remaining leaf is the density computation with lists and frozen slots fixed. -/
def FrozenStratumRectanglesStatement : Prop :=
  HalfEventsBorelStatement → EligibilityBorelStatement → AllocationBorelStatement →
  ExposureBorelStatement → AllocationWeightsInvariant →
  FiberEncodingStatement → PermutationExtensionStatement → SurvivalFactorizationStatement →
  ∀ p, standing p → ∀ L : Allocation p, ∀ σ : Equiv.Perm (Row p),
    ∃ νref : Measure (Exposed p),
      ∀ U : Set (Exposed p), MeasurableSet U →
      ∀ V : Set (Marked p), MeasurableSet V →
        frozenStratum p L σ ((expose p ⁻¹' U) ∩ V) =
          ∫⁻ E in U, matchingRaw p E V ∂νref

end SFLean.Full.Contrib.CC01.Dens

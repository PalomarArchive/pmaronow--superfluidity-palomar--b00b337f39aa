module

public import SFLean.W.CC01.Factor.FrozenClasses
public import SFLean.W.CC01.Factor.AllocationWeights
public import SFLean.W.CC01.Factor.FreeRows

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open SFLean.Full.W.CC01.Factor
open SFLean.Full.W.CC01.Dens (finiteClass)

/-- The normalized contribution of one literal full assignment. -/
def permutationSlab (p : Parameters) (π : Equiv.Perm (Row p)) : Measure (SlabSample p) :=
  ((p.N.factorial : ℝ≥0∞) * mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ •
    ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod
      (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind (slabComponent p π)

/-- One allocation atom with its original conditional probability. -/
def allocationComponent (p : Parameters) (L : Allocation p)
    (π : Equiv.Perm (Row p)) : Measure (Marked p) :=
  ((permutationSlab p π).withDensity (fun s => allocationWeight p s L)).map
    (fun s => (s,L))

/-- One frozen injection, averaged over all its full-assignment representatives. -/
def frozenStratum (p : Parameters) (L : Allocation p)
    (σ : Equiv.Perm (Row p)) : Measure (Marked p) :=
  ((finiteClass (agreesOutside p L) σ).card : ℝ≥0∞)⁻¹ •
    ∑ τ ∈ finiteClass (agreesOutside p L) σ, allocationComponent p L τ

/-- The concrete fixed-allocation, fixed-frozen-assignment integration leaf. -/
def FrozenStratumRectanglesStatement : Prop :=
  ∀ p, standing p → ∀ L : Allocation p, ∀ σ : Equiv.Perm (Row p),
    ∃ νref : Measure (Exposed p),
      ∀ U : Set (Exposed p), MeasurableSet U →
      ∀ V : Set (Marked p), MeasurableSet V →
        frozenStratum p L σ ((expose p ⁻¹' U) ∩ V) =
          ∫⁻ E in U, matchingRaw p E V ∂νref

/-- The single global rectangle identity, prior to the all-test upgrade. -/
def ExposureRectanglesStatement : Prop :=
  ∀ p, standing p → ∃ νref : Measure (Exposed p),
    ∀ U : Set (Exposed p), MeasurableSet U →
    ∀ V : Set (Marked p), MeasurableSet V →
      markedSlab p ((expose p ⁻¹' U) ∩ V) = ∫⁻ E in U, matchingRaw p E V ∂νref

end SFLean.Full.Contrib.CC01.Factor

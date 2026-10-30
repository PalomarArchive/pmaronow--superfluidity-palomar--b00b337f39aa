module

public import SFLean.Full.Torus.Events
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

/-! Hidden matching reference measure and exact conditional-law obligations, P:3535–3601. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def frozenPath (p : SlabParams) (E : Exposed p) (i : Row p) : RowPath p :=
  match E.2.2.2 i with | Sum.inr (_,ω) => ω | Sum.inl _ => ContinuousMap.const Time 0
def matchesFrozen (p : SlabParams) (E : Exposed p) (π : Equiv.Perm (Row p)) : Prop :=
  ∀ i j ω, E.2.2.2 i = Sum.inr (j,ω) → π i = j
def referenceRow (p : SlabParams) (E : Exposed p) (π : Equiv.Perm (Row p))
    (i : Row p) : Measure (RowPath p) :=
  if i ∈ rows p E then rowKernel p E i (π i) else Measure.dirac (frozenPath p E i)
def pairCheck (p : SlabParams) (E : Exposed p) (ω : Row p → RowPath p) : Prop :=
  ∀ i ∈ rows p E, ∀ k ∈ rows p E, i < k → pass p E i k (ω i) (ω k)
def joinRows (p : SlabParams) (ω : Row p → RowPath p) : ConfigurationPath p.N (side p) :=
  ⟨fun t i => ω i t, by fun_prop⟩
def reconstruct (p : SlabParams) (E : Exposed p) (π : Equiv.Perm (Row p))
    (ω : Row p → RowPath p) : Marked p :=
  ((E.1,(⟨π,π.bijective⟩,joinRows p ω)),E.2.2.1)
/-- Equation (9.4) (`eq:slab-matching-measure`), fixed matching, P:3545. -/
def matchingMeasure (p : SlabParams) (E : Exposed p) (π : Equiv.Perm (Row p)) :
    Measure (Marked p) :=
  if matchesFrozen p E π then
    (((Measure.pi (referenceRow p E π)).restrict {ω | pairCheck p E ω}).map
      (reconstruct p E π)) else 0
def matchingRaw (p : SlabParams) (E : Exposed p) : Measure (Marked p) :=
  Measure.sum (matchingMeasure p E)
def Xi (p : SlabParams) (E : Exposed p) : ℝ≥0∞ := matchingRaw p E univ
def defaultMarked (p : SlabParams) : Marked p :=
  (((0,0),(⟨id,Function.bijective_id⟩,ContinuousMap.const Time 0)),fun _ => ⟨[]⟩)
/-- Equation (9.5), with a fixed probability default on zero or infinite fibers. -/
def conditionalLaw (p : SlabParams) (E : Exposed p) : Measure (Marked p) :=
  if Xi p E ≠ 0 ∧ Xi p E ≠ ⊤ then (Xi p E)⁻¹ • matchingRaw p E
    else Measure.dirac (defaultMarked p)
def conditionalKernel (p : SlabParams) : ProbabilityTheory.Kernel (Exposed p) (Marked p) :=
  Classical.epsilon (fun κ => ∀ E, κ E = conditionalLaw p E)

/-- Local half tests are jointly Borel, including the frozen-obstacle parameter. -/
def HalfEventsBorelStatement : Prop :=
  ∀ p, standing p →
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} ∧
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} ∧
    (∀ i j, MeasurableSet {z : Exposed p × RowPath p | z.2 ∈ permitted p z.1 i j})
def EligibilityBorelStatement : Prop :=
  ∀ p, standing p → ∀ i, MeasurableSet {s : SlabSample p | eligible p s i}
def AllocationBorelStatement : Prop :=
  ∀ p, standing p →
    (∀ A : Set (Allocation p), MeasurableSet A → Measurable (fun s => allocationLaw p s A)) ∧
    (∀ s, IsProbabilityMeasure (allocationLaw p s))
def ExposureBorelStatement : Prop :=
  ∀ p, standing p → Measurable (expose p) ∧ MeasurableSet {z | selected p z}
def SlabProbabilityStatement : Prop :=
  ∀ p, standing p → IsProbabilityMeasure (ordinarySlab p) ∧
    IsProbabilityMeasure (markedSlab p) ∧ ∀ᵐ z ∂markedSlab p, selected p z
def RetainedEligibilityInvariantStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → ∀ π, matchesFrozen p E π →
    ∀ ω, (∀ i ∈ rows p E, ω i ∈ permitted p E i (π i)) →
      (∀ i ∉ rows p E, ω i = frozenPath p E i) →
      ∀ i ∈ rows p E, eligible p (reconstruct p E π ω).1 i
def FrozenEligibilityInvariantStatement : Prop :=
  ∀ p, standing p → ∀ z, selected p z → ∀ π,
    matchesFrozen p (expose p z) π → ∀ ω,
    (∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i) →
    ∀ i ∉ rows p (expose p z),
      (eligible p (reconstruct p (expose p z) π ω).1 i ↔ eligible p z.1 i)
def AllocationWeightsInvariant : Prop :=
  ∀ p, standing p → ∀ z, selected p z → ∀ π,
    matchesFrozen p (expose p z) π → ∀ ω,
    (∀ i ∈ rows p (expose p z), ω i ∈ permitted p (expose p z) i (π i)) →
    (∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i) →
    ∀ v, listChoices p (reconstruct p (expose p z) π ω).1 v = listChoices p z.1 v
def AllocationWeightInvariantStatement : Prop :=
  RetainedEligibilityInvariantStatement → FrozenEligibilityInvariantStatement → AllocationWeightsInvariant
def FiberEncodingStatement : Prop :=
  ∀ p, standing p → ∀ z, selected p z →
    reconstruct p (expose p z) (Equiv.ofBijective _ z.1.2.1.property) (pathOf p z.1) = z
def PermutationExtensionStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E →
    ∀ τ : Row p → Row p, Set.BijOn τ (rows p E) (slots p E) →
      ∃! π : Equiv.Perm (Row p), matchesFrozen p E π ∧ ∀ i ∈ rows p E, π i = τ i
def SurvivalFactorizationStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → ∀ π, matchesFrozen p E π →
    ∀ ω, (∀ i ∈ rows p E, ω i ∈ permitted p E i (π i)) →
      (∀ i ∉ rows p E, ω i = frozenPath p E i) →
        (validSample p (reconstruct p E π ω).1 ↔ pairCheck p E ω)

/-- Equation (9.6): the reference exposed measure is existential data, fixed by the test identity. -/
def Factorization (p : SlabParams) : Prop :=
  ∃ νref : Measure (Exposed p),
    ∀ f : Exposed p × Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (expose p z,z) ∂markedSlab p) =
        ∫⁻ E, ∫⁻ z, f (E,z) ∂matchingRaw p E ∂νref
def DensityFactorizationStatement : Prop :=
  HalfEventsBorelStatement → EligibilityBorelStatement → AllocationBorelStatement →
  ExposureBorelStatement → AllocationWeightsInvariant →
  FiberEncodingStatement → PermutationExtensionStatement → SurvivalFactorizationStatement →
  ∀ p, standing p → Factorization p
def MatchingKernelBorelStatement : Prop :=
  HalfEventsBorelStatement → ExposureBorelStatement →
  ∀ p, standing p → ∀ A : Set (Marked p), MeasurableSet A →
    Measurable (fun E => matchingRaw p E A)
def FiniteNormalizerStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → Xi p E < ⊤
def PositiveNormalizerStatement : Prop :=
  SlabProbabilityStatement → HalfEventsBorelStatement → ExposureBorelStatement →
  MatchingKernelBorelStatement → FiniteNormalizerStatement →
  (∀ p, standing p → Factorization p) →
    ∀ p, standing p → ∀ᵐ E ∂exposedLaw p, 0 < Xi p E ∧ Xi p E < ⊤
def ConditionalKernelStatement : Prop :=
  MatchingKernelBorelStatement → HalfEventsBorelStatement → ExposureBorelStatement →
    ∀ p, standing p → (∀ E, conditionalKernel p E = conditionalLaw p E) ∧
      ProbabilityTheory.IsMarkovKernel (conditionalKernel p)
def ConditionalDisintegrationStatement : Prop :=
  SlabProbabilityStatement → HalfEventsBorelStatement → ExposureBorelStatement → MatchingKernelBorelStatement →
  ConditionalKernelStatement → PositiveNormalizerStatement → FiniteNormalizerStatement →
  (∀ p, standing p → Factorization p) →
    ∀ p, standing p → markedSlab p = (exposedLaw p).bind (conditionalKernel p) ∧
      ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E, expose p z = E
def SlabLawStatement : Prop :=
  ∀ p, standing p → IsProbabilityMeasure (markedSlab p) ∧ Measurable (expose p) ∧
    (∀ᵐ E ∂exposedLaw p, 0 < Xi p E ∧ Xi p E < ⊤) ∧
    (∀ E, conditionalKernel p E = conditionalLaw p E) ∧
    ProbabilityTheory.IsMarkovKernel (conditionalKernel p) ∧
    markedSlab p = (exposedLaw p).bind (conditionalKernel p) ∧
    ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E, expose p z = E

theorem assemble_slab_law
    (hb : HalfEventsBorelStatement) (he : EligibilityBorelStatement)
    (ha : AllocationBorelStatement) (hx : ExposureBorelStatement)
    (hp : SlabProbabilityStatement) (hr : RetainedEligibilityInvariantStatement)
    (hf : FrozenEligibilityInvariantStatement) (hw : AllocationWeightInvariantStatement)
    (hc : FiberEncodingStatement) (hperm : PermutationExtensionStatement)
    (hsurvive : SurvivalFactorizationStatement)
    (hfac : DensityFactorizationStatement) (hk : MatchingKernelBorelStatement)
    (hpos : PositiveNormalizerStatement) (hfinite : FiniteNormalizerStatement) (hcond : ConditionalKernelStatement)
    (hdis : ConditionalDisintegrationStatement) : SlabLawStatement := by
  have hfactor := hfac hb he ha hx (hw hr hf) hc hperm hsurvive
  intro p hs
  have hκ := hcond hk hb hx p hs
  have hd := hdis hp hb hx hk hcond hpos hfinite hfactor p hs
  exact ⟨(hp p hs).2.1,(hx p hs).1,hpos hp hb hx hk hfinite hfactor p hs,
    hκ.1,hκ.2,hd.1,hd.2⟩

end SFLean.Full.Torus

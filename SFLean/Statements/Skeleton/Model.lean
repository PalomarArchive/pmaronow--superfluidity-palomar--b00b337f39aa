module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import SFLean.Statements.Skeleton.Routes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SFLean.Skeleton

/-- Proposition 5.6 (`prop:var-one-slab`): the two additive observables. -/
inductive Observable where
  | winding
  | area

/-- Chapters 10–11 (`sec:stiff-setting`, `sec:ncri-setting`): observable of each geometry. -/
def Domain.observable : Domain → Observable
  | .torus => .winding
  | .box _ => .area

/-- Definition 7.2 (`def:surgery-hypotheses`): generic lattice scale used in (H5). -/
def familyScale (d : Domain) (q : ScaledParams) : ℕ :=
  match d with
  | .torus => q.K
  | .box Ω => Hnat Ω.Rin q.K

/-- Proposition 6.6 (`prop:routes-nominal`): geometric thresholds of the two families. -/
def FamilyLarge (d : Domain) (q : ScaledParams) : Prop :=
  match d with
  | .torus => 20 ≤ q.K
  | .box Ω => 2 ^ 14 ≤ Hnat Ω.Rin q.K

/-- Definition 3.7 (`def:id-path-measure`): Bose path data at fixed physical parameters.
Reading: variance, response, and free energy are abstract citation-level functionals,
indexed by their actual law. They are not defined as the variance or response of the
path maps. A physical realization must identify them with the formulas of Chapter 3.
-/
structure BoseModel where
  /-- The configurations of Bose paths. -/
  Path : Type
  /-- Definition 3.7 (`def:id-path-measure`): the measurable structure supplied with the model type. -/
  [instPath : MeasurableSpace Path]
  /-- The Bose path law. -/
  μ : Measure Path
  /-- The winding vector. -/
  W : Path → R3
  /-- The stochastic area vector. -/
  area : Path → R3
  /-- The variance of the named observable under the supplied path law. -/
  variance : Observable → Measure Path → R3 → ℝ
  /-- The superfluid fraction of this gas. -/
  fs : ℝ
  /-- The moment of inertia, direction and reference point in unit coordinates. -/
  inertia : R3 → R3 → ℝ
  /-- The classical moment of inertia, with the same axis convention. -/
  classicalInertia : R3 → R3 → ℝ
  /-- The twisted free energy. -/
  freeEnergy : ℝ → ℝ

attribute [instance] BoseModel.instPath

/-- Theorem 1.2 (`thm:main-ncri`): the least area variance on the Euclidean unit sphere. -/
def BoseModel.lambdaMin (B : BoseModel) : ℝ :=
  sInf {v : ℝ | ∃ n : R3, ‖n‖ = 1 ∧ v = B.variance .area B.μ n}

/-- Proposition 9.5 (`prop:slab-law`): distinct slab, marked, exposed and matching data.
Reading: certificates, fiber predicates, chi square, gain and route expectations
are abstract citation-level data. Their names do not establish any probabilistic
identity. A realization must identify them with Definitions 7.1, 7.5 and 8.4 and
the corresponding integrals; explicit Borel and regularity obligations are separate.
-/
structure SlabModel where
  /-- Proposition 9.5 (`prop:slab-law`): the named space carried by this model. -/
  Sample : Type
  /-- Proposition 9.5 (`prop:slab-law`): the measurable structure supplied with the model type. -/
  [instSample : MeasurableSpace Sample]
  /-- Proposition 9.5 (`prop:slab-law`): the named space carried by this model. -/
  Exp : Type
  /-- Proposition 9.5 (`prop:slab-law`): the measurable structure supplied with the model type. -/
  [instExp : MeasurableSpace Exp]
  /-- Proposition 9.5 (`prop:slab-law`): the named space carried by this model. -/
  State : Type
  /-- Proposition 9.5 (`prop:slab-law`): the measurable structure supplied with the model type. -/
  [instState : MeasurableSpace State]
  /-- Proposition 9.5 (`prop:slab-law`): the named space carried by this model. -/
  Marked : Type
  /-- Proposition 9.5 (`prop:slab-law`): the measurable structure supplied with the model type. -/
  [instMarked : MeasurableSpace Marked]
  /-- Proposition 9.5 (`prop:slab-law`): the named space carried by this model. -/
  Cell : Type
  /-- Proposition 9.5 (`prop:slab-law`): the named space carried by this model. -/
  Path : Type
  /-- Proposition 9.5 (`prop:slab-law`): the measurable structure supplied with the model type. -/
  [instPath : MeasurableSpace Path]
  /-- The joint sample law of Chapter 9. -/
  P : Measure Sample
  /-- The purified sample law of Equation (8.3). -/
  Ppur : Measure Sample
  /-- The exposed data law of Definition 7.1. -/
  ν : Measure Exp
  /-- The matching law of Definition 7.1. -/
  μ : Measure State
  /-- The marked one slab law of Section 10.1. -/
  μm : Measure Marked
  /-- The conditional matching law given the exposed data. -/
  μE : ProbabilityTheory.Kernel Exp State
  /-- Proposition 9.5 (`prop:slab-law`): the recorded exposed datum or requirement, with its displayed dependencies. -/
  exposed : Sample → Exp
  /-- Proposition 9.5 (`prop:slab-law`): the recorded state datum or requirement, with its displayed dependencies. -/
  state : Sample → State
  /-- Proposition 9.5 (`prop:slab-law`): the recorded stateExposed datum or requirement, with its displayed dependencies. -/
  stateExposed : State → Exp
  /-- Proposition 9.5 (`prop:slab-law`): the recorded markedState datum or requirement, with its displayed dependencies. -/
  markedState : Marked → State
  /-- Active cells, finite also in a container. -/
  active : Finset Cell
  /-- Definition 8.4 (`def:thermal-certificate`): abstract local-conditions event
  at upper visitor bound H1, including occupation, close-pair, regular-path and
  path-diameter tests. It requires identification with those tests in a realization. -/
  certificate : ℝ → Cell → Sample → Prop
  /-- The number of paths starting at a cell, in Definition 8.4. -/
  initialCount : Cell → Sample → ℕ
  /-- Row and slot sets of Definition 7.1. -/
  rows : Exp → Finset ℕ
  /-- Proposition 9.5 (`prop:slab-law`): the recorded slots datum or requirement, with its displayed dependencies. -/
  slots : Exp → Finset ℕ
  /-- Proposition 9.5 (`prop:slab-law`): the recorded anchor datum or requirement, with its displayed dependencies. -/
  anchor : Exp → ℕ → Cell
  /-- Proposition 9.5 (`prop:slab-law`): the recorded group datum or requirement, with its displayed dependencies. -/
  group : Exp → ℕ → ℕ
  /-- Proposition 9.5 (`prop:slab-law`): the recorded matching datum or requirement, with its displayed dependencies. -/
  matching : State → ℕ → ℕ
  /-- The accessibility indicators of Definition 7.1. -/
  accessible : Exp → ℕ → ℕ → Bool
  /-- The path measures and their permitted sets of Definition 7.1. -/
  kern : Exp → ℕ → ℕ → Measure Path
  /-- Proposition 9.5 (`prop:slab-law`): the recorded permitted datum or requirement, with its displayed dependencies. -/
  permitted : Exp → ℕ → ℕ → Set Path
  /-- Proposition 9.5 (`prop:slab-law`): the recorded pass datum or requirement, with its displayed dependencies. -/
  pass : Exp → ℕ → ℕ → Path → Path → Prop
  /-- Endpoint separation of Lemma 9.9. -/
  separated : ℝ → Exp → Prop
  /-- The scales of Equation (8.10), at C = 60. -/
  scales : Prop
  /-- Definition 7.1 (`def:surgery-system`): abstract contract for finite row
  and slot sets of equal cardinality; the rows are partitioned into disjoint
  groups, with at most M rows per cell in each of m groups. It includes
  measurable accessibility and path kernels, permitted path supports, symmetric
  measurable pair checks, finite positive normalizers almost everywhere, and
  the normalized conditional product formula for the matching and paths.
  The standard Borel spaces and basic measurable maps are also required
  explicitly by IsMatchingSystem. This predicate is a realization boundary. -/
  matchingData : ℕ → ℕ → Prop
  /-- Definition 7.2(H1) (`def:surgery-hypotheses`): abstract fiber locality at
  interaction radius R, including the displayed upper count of interacting rows. -/
  H1at : ℕ → ℝ → Exp → Prop
  /-- Crossed pairing mass bounds of (H2). -/
  H2at : ℝ → ℝ → Exp → Prop
  /-- Definition 7.2(H3) (`def:surgery-hypotheses`): abstract insertion inequality
  for every matching, crossed row, subset of other rows and every tuple of paths
  permitted for their own pairings, without accessibility or mutual-avoidance restrictions. -/
  H3at : ℝ → Exp → Prop
  /-- Definition 7.2(H3_1) (`def:surgery-hypotheses`): abstract one-opponent bound
  for every matching, crossed row, distinct opponent row and every permitted path. -/
  H31at : ℝ → Exp → Prop
  /-- Lemma 8.9 (`lem:thermal-useful`): abstract deterministic supply assertion:
  at a certified cell at least ell D/2 labels are eligible and at least nine tenths
  of these obey the success bound 0.9 on a target subset of measure at least 0.99,
  for every target cell. The certificate and bridge definitions require realization. -/
  usefulLabels : ℝ → ℝ → Prop
  /-- The route data, chosen separately for winding and area. -/
  routes : Observable → RouteModel Cell
  /-- Definition 7.5 (`def:surgery-move`): completed matching surgery at threshold mst. -/
  Q : Observable → ℕ → ProbabilityTheory.Kernel State State
  /-- Its identified marked lift at the same bad-set threshold mst. -/
  Qm : Observable → ℕ → ProbabilityTheory.Kernel Marked Marked
  /-- The group subprobability kernels at bad-set threshold mst, then group a. -/
  qGroup : Observable → ℕ → ℕ → ProbabilityTheory.Kernel State State
  /-- Chi square, indexed by its actual named law and transition. -/
  chiSq : Measure State → ProbabilityTheory.Kernel State State → ℝ≥0∞
  /-- The corresponding marked law functional. -/
  chiSqM : Measure Marked → ProbabilityTheory.Kernel Marked Marked → ℝ≥0∞
  /-- Group acceptance at threshold mst under the supplied matching law. -/
  acceptance : Observable → ℕ → Measure State → ℕ → ℝ
  /-- Acceptance of the average group kernel at threshold mst. -/
  totalAcceptance : Observable → ℕ → Measure State → ℝ
  /-- Mean change of an additive observable under the marked completed kernel. -/
  gain : Observable → R3 → Measure Marked → ProbabilityTheory.Kernel Marked Marked → ℝ
  /-- The additive slab observable. -/
  phi : Observable → R3 → Marked → ℝ
  /-- Preserving the exposed data and both slab cuts at threshold mst. -/
  preserves : Observable → ℕ → Prop
  /-- Preserving both slab cuts almost everywhere under the marked law. -/
  preservesCuts : ProbabilityTheory.Kernel Marked Marked → Prop
  /-- Definition 7.5 (`def:surgery-move`): abstract contract identifying the chosen
  kernels with the exact selection rates, positive-rate conditional resampling,
  zero-rate convention before division, Borel full-measure good fibers, identity
  completion on exceptional fibers, skeleton averaging, and the uniform average
  over groups, with the bad set defined using its supplied threshold mst.
  It also identifies the marked lift with this same threshold-dependent transition.
  All thresholds share the retained matching data, spaces, and laws above.
  ConstructedSurgery exposes the outgoing masses and group completion formulas. -/
  surgeryData : Observable → ℕ → Prop
  /-- At threshold mst, route area less length error, averaged over matching and skeleton laws. -/
  routeAreaExpectation : ℕ → ℝ → ℕ → ℝ
  /-- The per group mean change at threshold mst, with its named marked law. -/
  groupGain : Observable → ℕ → R3 → Measure Marked → ℕ → ℝ
  /-- The absolute convergence of per group gain integrals at threshold mst. -/
  groupGainIntegrable : Observable → ℕ → R3 → ℕ → Prop
  /-- Winding of the concatenated paths, expressed on the matching state. -/
  stateWinding : State → R3
  /-- Permitted path modifications along the specified accepted route. -/
  permittedMove : (o : Observable) → Exp → ℕ → State → State → (routes o).Route → Prop

attribute [instance] SlabModel.instSample SlabModel.instExp SlabModel.instState
  SlabModel.instMarked SlabModel.instPath

/-- Chapters 8–11 (`sec:stiff-parameters`): families of physical and local objects.
Every field is data. All properties enter through transparent named statements.
-/
structure World where
  /-- The bounded potentials in the insertion statements of Appendix B. -/
  Potential : Type
  /-- Boundedness, measurability and nonnegativity of a potential. -/
  potentialGood : Domain → Potential → Prop
  /-- The temperature free requirements quoted from BEC. -/
  torusSpatial : Spatial → Prop
  /-- The temperature free requirements of Appendix A. -/
  containerSpatial : Spatial → Prop
  /-- Nonemptiness of the hard sphere configuration domain. -/
  cfg : Domain → ℕ → ℝ → ℝ → Prop
  /-- Physical Bose data, with arguments domain, N, L, exclusion distance, temperature. -/
  bose : Domain → ℕ → ℝ → ℝ → ℝ → BoseModel
  /-- The slab model for each choice of spatial and scaled parameters. -/
  slab : Spatial → Domain → ScaledParams → SlabModel
  /-- The geometric thermal threshold of Appendix A, depending only on Omega and depth. -/
  KOmega : Container → ℝ → ℕ
  /-- The rotated container, whose correctness is stated in Chapter 11 imports. -/
  rotate : Rotation → Container → Container
  /-- Free energy increments in an arbitrary bounded nonnegative field. -/
  freeIncrement : Domain → ScaledParams → ℕ → Potential → ℝ
  /-- Corollary 1.4 (`cor:main-winding-scaling`): the probability law of
  W divided by the square root of beta times rho times L. Its exact pushforward
  identification is required by NormalizedWindingLawHolds; limits range over all laws. -/
  normalizedLaw : ℕ → ℝ → ℝ → ℝ → ℝ → ProbabilityMeasure R3

/-- Section 8.1 (`sec:thermal-setting`): common temperature free admissibility. -/
def SpatialAdmissible (W : World) (sc : Spatial) : Prop :=
  sc.Basic ∧ W.torusSpatial sc ∧ W.containerSpatial sc

/-- Equations (8.1), (11.1) (`eq:ncri-scaled`): a meaningful scaled gas. -/
def ScaledValid (d : Domain) (q : ScaledParams) : Prop :=
  0 < q.K ∧ 0 < q.N ∧ 0 < d.unitSize ∧ 0 < q.D d ∧ 0 < q.T

/-- Equation (8.1) (`eq:thermal-window`): the explicit thermal window. -/
def ThermalWindow (sc : Spatial) (d : Domain) (q : ScaledParams) (κ : ℝ) : Prop :=
  ScaledValid d q ∧ 1 < q.D d ∧ q.α ∈ Set.Icc (sc.α0 / 2) (2 * sc.α0) ∧
  q.T ≤ κ * sc.α0 / Real.log (q.D d)

/-- Theorem 3.10 and Corollary 1.4 (`thm:id-subgaussian`, `cor:main-winding-scaling`):
the normalized laws are actual pushforwards of the measurable winding vector.
This is part of the identity citation, not an arbitrary convergence predicate. -/
def NormalizedWindingLawHolds (W : World) : Prop :=
  ∀ (N : ℕ) (L a T ρ : ℝ), 0 < N → 0 < L → 0 < a → 0 < T → 0 < ρ →
    W.cfg .torus N L a →
    let B := W.bose .torus N L a T
    IsProbabilityMeasure B.μ ∧ Measurable B.W ∧
    (W.normalizedLaw N L a T ρ : Measure R3) =
      B.μ.map (fun x => ((1 / T) * ρ * L) ^ (-(1 / 2) : ℝ) • B.W x)

end SFLean.Skeleton

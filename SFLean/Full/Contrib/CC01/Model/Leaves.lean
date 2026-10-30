module

public import SFLean.Full.Contrib.CC01.Model.Generic

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

/-- Candidate data carry no matching, analytic, probability or rate laws. -/
structure Data (d : Context) where
  seed : SFLean.SkeletonB.SurgeryModel
  project : seed.X → ConfigurationPath d.count
  moves : Measure (Move d.count)
  sourceRows : RowMixture d.count
  targetRows : RowMixture d.count

abbrev Family := (d : Context) → Data d

/-- Install every scalar from the prepared choices and use the actual exposure marginal. -/
def base (d : Context) (A : Data d) : SFLean.SkeletonB.SurgeryModel :=
  { A.seed with
    m := groupCount d.choices.toGroupChoice d.D
    M := d.choices.M
    mst := badThreshold d.spatial d.choices.toGroupChoice
    cmp := comparison d
    ν := A.seed.μ.map A.seed.exposed }

def model (d : Context) (A : Data d) : SFLean.SkeletonB.SurgeryModel :=
  SFLean.Full.Torus.canonicalModel (base d A)

def marked (d : Context) (A : Data d) : MarkedSlab d.count where
  model := model d A
  project := A.project
  moves := A.moves
  sourceRows := A.sourceRows
  targetRows := A.targetRows
  routes := surgeryConstants d.choices.toRouteChoice
  p := groupBase d.spatial d.choices.toGroupChoice
  px := crossBase d.spatial d.choices.toGroupChoice
  lambda := lambda0 d.spatial d.choices.toThermalChoice
  epsilon := d.choices.epsilon
  reconstruction := d.choices.reconstruction

/-- One physical marginal identity; it includes the measurable map it uses. -/
def ProjectionStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    Measurable (F d).project ∧
    (F d).seed.μ.map (F d).project =
      slabLaw d.container d.count (latticeLength d.scale) (d.alpha/d.D)
        d.temperature d.duration

/-- The common original-label coding is jointly Borel. -/
def BorelCodingStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    (base d (F d)).MeasurableFamilyLaws ∧
    Countable (F d).seed.Cell ∧ StandardBorelSpace (F d).seed.Exp ∧
    StandardBorelSpace (F d).seed.X ∧ StandardBorelSpace (F d).seed.Path ∧
    Measurable (F d).seed.exposed

/-- Finite row-slot coding, including the null-exposure convention. -/
def RowCodingStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    let S := base d (F d)
    (∀ E, Nonempty (S.I E ≃ S.J E)) ∧
    (∀ E, (S.rows E).Λact = S.active ∧ (S.rows E).M = S.M ∧
      (S.rows E).mstar = S.mst ∧ SFLean.Surgery.RowLaws (S.rows E) ∧
      (∀ i, (S.rows E).grp i ∈ Finset.Icc 1 S.m) ∧
      Measurable (S.embed E) ∧ (∀ y, S.exposed (S.embed E y) = E) ∧
      (∀ x, S.exposed x = E → ∃ y, S.embed E y = x) ∧
      Function.Injective (S.embed E)) ∧
    ∀ x, S.embed (S.exposed x) (S.decode x) = x

def FiberBorelStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    ∀ E, SFLean.Surgery.FiberLaws ((F d).seed.fiber E)

/-- This is the exposed finite matching normalizer, not a physical heat trace. -/
def FiberMassStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    0 < ((F d).seed.fiber E).Ξ ∧ ((F d).seed.fiber E).Ξ ≠ ⊤

def ConditionalMatchingStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    (F d).seed.cond E = (((F d).seed.fiber E).μE).map ((F d).seed.embed E)

def ConditionalMarkovStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → IsMarkovKernel (F d).seed.cond

def ConditionalConcentrationStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    ∀ᵐ x ∂(F d).seed.cond E, (F d).seed.exposed x = E

def ConditionalCompositionStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    (base d (F d)).ν.bind (F d).seed.cond = (F d).seed.μ

/-- Integer-cell metric transport, without any stochastic estimate. -/
def CellGeometryStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    SFLean.Surgery.GeomLaws (F d).seed.geom ∧
    SFLean.Surgery.BallBound (F d).seed.geom 123 (247^3)

def DistantCheckStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    SFLean.Surgery.H1at (F d).seed.geom ((F d).seed.rows E) ((F d).seed.fiber E) 123

def CrossedMassStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    SFLean.Surgery.H2at (F d).seed.geom ((F d).seed.rows E) ((F d).seed.fiber E)
      (comparison d).zlo (comparison d).zhi

def InsertionStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    SFLean.Surgery.H3at (F d).seed.geom ((F d).seed.rows E) ((F d).seed.fiber E)
      (comparison d).ηglob

def OpponentStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂(base d (F d)).ν,
    SFLean.Surgery.H31at (F d).seed.geom ((F d).seed.rows E) ((F d).seed.fiber E)
      (comparison d).η1

/-- Single-group and two-group estimates are separate mathematical obligations. -/
def SingleVulnerableStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    (base d (F d)).H4 (groupBase d.spatial d.choices.toGroupChoice)

def PairVulnerableStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    (base d (F d)).H4plus (crossBase d.spatial d.choices.toGroupChoice)

/-- The deterministic and Borel dictionary for the finite inner-cube router. -/
def RouteCodingStatement (F : Family) : Prop :=
  Local.PackageStatement → AreaRouteDictionaryStatement → ∀ d, d.ready →
    let S := base d (F d)
    StandardBorelSpace S.Skel ∧ S.envMeas = ⊤ ∧ IsProbabilityMeasure S.skelLaw ∧
    (∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ}) ∧
    (∀ l, MeasurableSet {Γ | S.router.skelCells Γ = l}) ∧
    (∀ a, Measurable (S.bad a)) ∧ (∀ a, Measurable (S.vulnerable a)) ∧
    (∀ E, SFLean.Surgery.H5a (S.rows E) S.router) ∧
    ∀ Γ Γ' V B, V ⊆ S.active → B ⊆ V →
      SFLean.Surgery.H5c S.router S.cmp.R S.cmp.Rc d.choices.constants.Cch Γ Γ' V B

def RouteRejectionStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    SFLean.SkeletonB.H5b (base d (F d)) (surgeryConstants d.choices.toRouteChoice)

def RouteMomentStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    SFLean.SkeletonB.H5d (base d (F d)) (surgeryConstants d.choices.toRouteChoice) d.H

def CutDictionaryStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∃ G : Set (F d).seed.X,
    MeasurableSet G ∧ (∀ᵐ x ∂(F d).seed.μ, x ∈ G) ∧
    ∀ x ∈ G, ∀ y ∈ G, (F d).seed.exposed x = (F d).seed.exposed y →
      sameCuts ((F d).project x) ((F d).project y)

def MoveProjectionStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    (F d).moves.map (fun m => (source m, destination m)) =
      ((model d (F d)).μ.compProd (model d (F d)).averageAccepted).map
        (fun z => ((F d).project z.1, (F d).project z.2))

def MoveSupportStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ m ∂(F d).moves,
    validMove m ∧ hasArea (source m) ∧ hasArea (destination m)

def RouteAreaStatement (F : Family) : Prop :=
  Local.PackageStatement → AreaRouteDictionaryStatement → ∀ d, d.ready →
    Integrable routeArea (F d).moves ∧ Integrable lengthReal (F d).moves ∧
    ∀ᵐ m ∂(F d).moves,
      ((d.H/64 : ℕ) : ℝ)^2/250 ≤ routeArea m ∧
      lengthReal m ≤ 124*((d.H/64 : ℕ) : ℝ)

/-- Only the conditional row estimate remains; finite mixing and Markovness are separate. -/
def RowKernelStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    let R := if side then (F d).targetRows else (F d).sourceRows
    IsFiniteMeasure R.outer ∧ IsMarkovKernel R.conditional ∧
    ∀ᵐ e ∂ R.outer, dist (rowStart e) (rowEnd side e) ≤ 40 ∧
      R.raw e ≤ bridgeMeasure d.duration (rowStart e) (rowEnd side e) ∧
      lowerRowMass d.choices.t.val/2 ≤ (R.raw e univ).toReal ∧
      R.conditional e = normalize (R.raw e)

def RowRateStatement (F : Family) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    rowIdentity (F d).moves (if side then (F d).targetRows else (F d).sourceRows) side

end SFLean.Full.Contrib.CC01.Model

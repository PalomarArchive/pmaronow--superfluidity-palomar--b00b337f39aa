module

public import SFLean.Imports.Skeleton.Ch09
public import SFLean.Imports.Skeleton.Ch08
public import SFLean.Statements.SkeletonB.Model

@[expose] public section

/-! # Chapter 9 imported statements for Corollary 9.12 (`cor:slab-system`)
The L1 World, domains, named laws, qualifiers and threshold order are reused.
Local geometric and Brownian data are explicit realization inputs, not constructed here.
-/
noncomputable section
open MeasureTheory
open SFLean.Skeleton
open scoped ENNReal Classical
namespace SFLean.SkeletonB

/-- Definition 9.1 (`def:slab-half`): local lifted path and bridge data at one parameter point.
Oscillations, window diameters and midpoint bridge probabilities retain the Chapter 8
meaning; identification with continuous-path geometry is a realization boundary. -/
structure SlabLocalData (S : SlabModel) where
  /-- Lemma 9.4 (`lem:slab-range`): cell distance and face neighbors. -/
  geom : Surgery.CellGeom S.Cell
  /-- Lemma 9.4 (`lem:slab-range`): lifted cell centers. -/
  center : S.Cell → R3
  /-- Definition 9.1 (`def:slab-half`): lifted path coordinates in the local chart. -/
  path : S.Cell → S.Path → ℝ → R3
  /-- Equation (8.6) (`eq:thermal-mesh`), following display: normalized mesh oscillations. -/
  osc : S.Path → ℕ → ℝ
  /-- Definition 9.1 (`def:slab-half`): lifted path diameter on a time window. -/
  diam : S.Path → Set ℝ → ℝ
  /-- Definition 9.2 (`def:slab-eligible`): exposed initial positions of all labels. -/
  Y : S.Exp → S.Cell → ℕ → R3
  /-- Definition 9.2 (`def:slab-eligible`): exposed terminal positions of all labels. -/
  Z : S.Exp → S.Cell → ℕ → R3
  /-- Definition 9.2 (`def:slab-eligible`): home cells of all original labels. -/
  home : S.Exp → ℕ → S.Cell
  /-- Definition 9.2 (`def:slab-eligible`): torus or Euclidean endpoint distance. -/
  endpointDistance : R3 → R3 → ℝ
  /-- Definition 9.2 (`def:slab-eligible`): original paths in the sampled slab. -/
  samplePath : S.Sample → ℕ → S.Path
  /-- Definition 9.2 (`def:slab-eligible`): original endpoint assignment. -/
  sampleMatching : S.Sample → ℕ → ℕ
  /-- Definition 8.3 (`def:thermal-regular`), Equation (8.7) (`eq:thermal-regular`): full regularity predicate. -/
  regular : S.Path → Prop
  /-- Equation (9.3) (`eq:slab-kernel`): unnormalized bridge before restrictions. -/
  bridge : S.Exp → ℕ → ℕ → Measure S.Path
  /-- Equation (9.3) (`eq:slab-kernel`): avoidance of frozen paths and walls. -/
  avoidsFrozen : S.Exp → S.Path → Prop
  /-- Definition 9.7 (`def:slab-access`): first-half normalized bridge success probability. -/
  pMinus : S.Exp → ℕ → R3 → ℝ
  /-- Definition 9.7 (`def:slab-access`): second-half normalized bridge success probability. -/
  pPlus : S.Exp → ℕ → R3 → ℝ
  /-- Definition 9.7 (`def:slab-access`): named spatial measure on each target cell. -/
  cellLaw : S.Cell → Measure R3
  /-- Definition 9.7 (`def:slab-access`): the seven target cells. -/
  targets : S.Cell → Finset S.Cell

/-- Definition 9.7 (`def:slab-access`): half-open unit cube centered at a cell. -/
def CellBox (S : SlabModel) (A : SlabLocalData S) (v : S.Cell) : Set R3 :=
  {u | ∀ k : Fin 3, A.center v k - 1/2 ≤ u k ∧ u k < A.center v k + 1/2}
/-- Section 9.1 and Definition 9.7 (`sec:slab-setting`, `def:slab-access`):
the target cells are the anchor and its face neighbors, and their spatial laws
are restrictions of the named Euclidean measure to the half-open unit cubes.
This is a physical input; no probability normalization is introduced. -/
def LocalAccessLaws (S : SlabModel) (A : SlabLocalData S) : Prop :=
  (∀ v w, w ∈ A.targets v ↔ w = v ∨ A.geom.face v w) ∧
  (∀ w, A.cellLaw w = Skeleton.leb3.restrict (CellBox S A w))

/-- Definition 9.1 (`def:slab-half`): minus half, using h₀=D⁻¹ and s₀=b₀D⁻¹ᐟ³.
Used only under Standing, which supplies positive mesh and density scales. -/
def HalfMinus (S : SlabModel) (A : SlabLocalData S) (sc : Spatial)
    (d : Domain) (q : ScaledParams) (v : S.Cell) (y : R3) (ω : S.Path) : Prop :=
  let mt := Nat.ceil (q.t / (q.r d)^2)
  A.path v ω 0 = y ∧ (∀ s ∈ Set.Icc 0 q.t, ‖A.path v ω s-y‖ ≤ 20) ∧
  (∀ k ∈ Finset.Icc 1 mt, A.osc ω k ≤ (q.D d)^(1/12 : ℝ)) ∧
  (mt : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 mt, (1+A.osc ω k)^3 ≤ 2*sc.Creg ∧
  A.diam ω (Set.Icc 0 (q.D d)⁻¹) ≤ sc.b0*(q.D d)^(-(1/3 : ℝ))/8
/-- Definition 9.1 (`def:slab-half`): plus half, with the mirrored window. -/
def HalfPlus (S : SlabModel) (A : SlabLocalData S) (sc : Spatial)
    (d : Domain) (q : ScaledParams) (v : S.Cell) (z : R3) (ω : S.Path) : Prop :=
  let mt := Nat.ceil (q.t / (q.r d)^2)
  A.path v ω (2*q.t) = z ∧ (∀ s ∈ Set.Icc q.t (2*q.t), ‖A.path v ω s-z‖ ≤ 20) ∧
  (∀ k ∈ Finset.Icc (mt+1) (2*mt), A.osc ω k ≤ (q.D d)^(1/12 : ℝ)) ∧
  (mt : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (mt+1) (2*mt), (1+A.osc ω k)^3 ≤ 2*sc.Creg ∧
  A.diam ω (Set.Icc (2*q.t-(q.D d)⁻¹) (2*q.t)) ≤ sc.b0*(q.D d)^(-(1/3 : ℝ))/8
/-- Definition 9.2 (`def:slab-eligible`): endpoint separation and the two half events. -/
def Eligible (S : SlabModel) (A : SlabLocalData S) (sc : Spatial)
    (d : Domain) (q : ScaledParams) (s : S.Sample) (i : ℕ) : Prop :=
  let E := S.exposed s
  let j := A.sampleMatching s i
  let v := A.home E i
  let s0 := sc.b0*(q.D d)^(-(1/3 : ℝ))
  i ∈ Finset.Icc 1 q.N ∧
  (∀ k ∈ Finset.Icc 1 q.N, k ≠ i → s0 < A.endpointDistance (A.Y E v i) (A.Y E v k)) ∧
  (∀ l ∈ Finset.Icc 1 q.N, l ≠ j → s0 < A.endpointDistance (A.Z E v j) (A.Z E v l)) ∧
  HalfMinus S A sc d q v (A.Y E v i) (A.samplePath s i) ∧
  HalfPlus S A sc d q v (A.Z E v j) (A.samplePath s i)
/-- Definition 9.7, (9.7) (`def:slab-access`, `eq:slab-access`): accessibility
under the target-cell and spatial-measure identification in LocalAccessLaws. -/
def Accessible (S : SlabModel) (A : SlabLocalData S) (E : S.Exp) (i j : ℕ) : Prop :=
  ∀ w ∈ A.targets (S.anchor E i),
    ENNReal.ofReal (0.99 : ℝ) ≤ A.cellLaw w {u | (0.9 : ℝ) ≤ A.pMinus E i u*A.pPlus E j u}
/-- Definition 9.7 (`def:slab-access`): identify the explicit test with L1 accessibility. -/
def DefSlabAccessStatement (S : SlabModel) (A : SlabLocalData S) : Prop :=
  ∀ E, ∀ i ∈ S.rows E, ∀ j ∈ S.slots E,
    S.accessible E i j = true ↔ Accessible S A E i j
/-- Definitions 9.1–9.2, (9.3) (`def:slab-half`, `def:slab-eligible`, `eq:slab-kernel`):
bridge restriction and permitted sets. These identify supplied local geometric data. -/
def DefSlabKernelStatement (W : World)
    (A : ∀ sc d q, SlabLocalData (W.slab sc d q)) : Prop :=
  ∀ sc d q, Standing W sc d q → ∀ E,
  ∀ i ∈ (W.slab sc d q).rows E, ∀ j ∈ (W.slab sc d q).slots E,
    (W.slab sc d q).kern E i j = ((A sc d q).bridge E i j).restrict
      {ω | HalfMinus _ (A sc d q) sc d q ((W.slab sc d q).anchor E i)
        ((A sc d q).Y E ((W.slab sc d q).anchor E i) i) ω ∧
        HalfPlus _ (A sc d q) sc d q ((W.slab sc d q).anchor E i)
        ((A sc d q).Z E ((W.slab sc d q).anchor E i) j) ω ∧ (A sc d q).avoidsFrozen E ω} ∧
    (W.slab sc d q).permitted E i j =
      {ω | HalfMinus _ (A sc d q) sc d q ((W.slab sc d q).anchor E i)
        ((A sc d q).Y E ((W.slab sc d q).anchor E i) i) ω ∧
        HalfPlus _ (A sc d q) sc d q ((W.slab sc d q).anchor E i)
        ((A sc d q).Z E ((W.slab sc d q).anchor E i) j) ω ∧ (A sc d q).avoidsFrozen E ω}
/-- Lemma 9.3 (`lem:slab-eligible`): geometric consequences needed by range and useful rows.
The endpoint, oscillation and window assertions remain explicit. -/
def LemSlabEligibleStatement (W : World)
    (A : ∀ sc d q, SlabLocalData (W.slab sc d q)) : Prop :=
  ∀ sc d q, Standing W sc d q →
  let S := W.slab sc d q
  let B := A sc d q
  (∀ v ω, B.regular ω → (∀ s ∈ Set.Icc 0 (2*q.t), ‖B.path v ω s-B.center v‖ ≤ 10) →
    HalfMinus S B sc d q v (B.path v ω 0) ω ∧ HalfPlus S B sc d q v (B.path v ω (2*q.t)) ω) ∧
  (∀ v y z ω, HalfMinus S B sc d q v y ω → HalfPlus S B sc d q v z ω →
    ‖z-y‖ ≤ 40 ∧ (∀ s ∈ Set.Icc 0 (2*q.t), ‖B.path v ω s-y‖ ≤ 60)) ∧
  (∀ v y ω ω', (∀ s ∈ Set.Icc 0 q.t, B.path v ω s = B.path v ω' s) →
    (HalfMinus S B sc d q v y ω ↔ HalfMinus S B sc d q v y ω')) ∧
  (∀ v z ω ω', (∀ s ∈ Set.Icc q.t (2*q.t), B.path v ω s = B.path v ω' s) →
    (HalfPlus S B sc d q v z ω ↔ HalfPlus S B sc d q v z ω'))
/-- Lemma 9.4 (`lem:slab-range`): range 61, interaction radius 123, nearby-row budget,
geometric separation of permitted paths, and wall containment of the half-event
intersection before imposing frozen avoidance or wall survival. -/
def LemSlabRangeStatement (W : World)
    (A : ∀ sc d q, SlabLocalData (W.slab sc d q)) : Prop :=
  ∀ sc d q, Standing W sc d q →
  let S := W.slab sc d q
  let B := A sc d q
  ∀ E, (∀ i ∈ S.rows E, ∀ j ∈ S.slots E, ∀ ω ∈ S.permitted E i j,
    ∀ s ∈ Set.Icc 0 (2*q.t), ‖B.path (S.anchor E i) ω s-B.center (S.anchor E i)‖ ≤ 61) ∧
    (∀ i ∈ S.rows E, ∀ k ∈ S.rows E,
      123 < B.geom.dist (S.anchor E i) (S.anchor E k) →
      ∀ ω ω', S.pass E i k ω ω') ∧
    (∀ i ∈ S.rows E,
      ((S.rows E).filter fun k => B.geom.dist (S.anchor E i) (S.anchor E k) ≤ 123).card ≤
        (247^3)*q.m*q.M) ∧
    (∀ i ∈ S.rows E, ∀ k ∈ S.rows E,
      123 < B.geom.dist (S.anchor E i) (S.anchor E k) →
      ∀ j ∈ S.slots E, ∀ l ∈ S.slots E,
      ∀ ω ∈ S.permitted E i j, ∀ ω' ∈ S.permitted E k l,
      ∀ s ∈ Set.Icc 0 (2*q.t),
        q.r d < B.endpointDistance
          (B.path (S.anchor E i) ω s) (B.path (S.anchor E k) ω' s)) ∧
    (match d with
    | .torus => True
    | .box Ω => ∀ i ∈ S.rows E, ∀ j ∈ S.slots E, ∀ ω,
        HalfMinus S B sc d q (S.anchor E i) (B.Y E (S.anchor E i) i) ω →
        HalfPlus S B sc d q (S.anchor E i) (B.Z E (S.anchor E i) j) ω →
        ∀ s ∈ Set.Icc 0 (2*q.t),
          ((q.K : ℝ)⁻¹ • B.path (S.anchor E i) ω s) ∈ Ω.carrier)
/-- Proposition 9.5 (`prop:slab-law`): matching-system law before the threshold choice.
Its abstract product-form component is the exact L1 matchingData boundary. -/
def PropSlabLawStatement (W : World) : Prop :=
  ∀ sc d q, Standing W sc d q → 1 ≤ q.m → 1 ≤ q.M →
    let S := W.slab sc d q
    S.P.map S.exposed = S.ν ∧ S.P.map S.state = S.μ ∧
    S.MeasurableMatchingData ∧ S.matchingData q.m q.M ∧
    IsProbabilityMeasure S.ν ∧ IsProbabilityMeasure S.μ ∧ S.μ = S.ν.bind S.μE
/-- Lemma 9.8 (`lem:slab-mass`): crossed masses and universal upper bound, every E. -/
def LemSlabMassStatement (W : World)
    (A : ∀ sc d q, SlabLocalData (W.slab sc d q)) : Prop :=
  ∀ sc d q, Standing W sc d q →
  let S := W.slab sc d q
  ∀ E, (∀ i ∈ S.rows E, ∀ j ∈ S.slots E,
    S.kern E i j Set.univ ≤ ENNReal.ofReal (zplus q.t)) ∧
  (∀ i ∈ S.rows E, ∀ k ∈ S.rows E,
    (S.anchor E i = S.anchor E k ∨ (A sc d q).geom.face (S.anchor E i) (S.anchor E k)) →
    ∀ j ∈ S.slots E, ∀ l ∈ S.slots E, S.accessible E i j = true → S.accessible E k l = true →
      ENNReal.ofReal (zminus q.t) ≤ S.kern E i l Set.univ ∧
      S.kern E i l Set.univ ≤ ENNReal.ofReal (zplus q.t))
/-- Lemma 9.9 (`lem:slab-insertion`): the exact two-law L1 import, unchanged. -/
def LemSlabInsertionStatement (W : World) : Prop := Skeleton.LemSlabInsertionStatement W
/-- Lemma 9.10 (`lem:slab-hypergeometric`): uniform sampling without replacement.
The finite sample law is named; its uniformity and probability status are hypotheses. -/
def LemSlabHypergeometricStatement : Prop :=
  ∀ (n M : ℕ) [ms : MeasurableSpace (Finset (Fin n))],
  ms = ⊤ →
  ∀ (β : Measure (Finset (Fin n))) (marks : Finset (Fin n)) (f : ℝ),
    IsProbabilityMeasure β → M ≤ n → f ∈ Set.Ioc (0 : ℝ) 1 →
    f*n ≤ (marks.card : ℝ) → (∀ᵐ U ∂β, U.card = M) →
    (∀ U : Finset (Fin n), U.card = M → β {U} = ((Nat.choose n M : ℝ≥0∞)⁻¹)) →
      β {U | ((U ∩ marks).card : ℝ) < f*M/2} ≤ ENNReal.ofReal (Real.exp (-f*M/8))
/-- Proposition 9.11 (`prop:slab-vulnerable`): admissibility at fixed constants.
This follows the binder order of the frozen Corollary 9.12 interface. -/
def VulnerablePremises (W : World) (sc : Spatial) (t D0 H1 p1 : ℝ) (M : ℕ) : Prop :=
  p1 ∈ Set.Ioo 0 1 ∧ 0 < H1 ∧ t ∈ Set.Ioc 0 1 ∧
  (∀ d q, UsefulSetting sc d q → q.t = t → D0 ≤ q.D d →
    (W.slab sc d q).usefulLabels H1 t) ∧
  16 ≤ qu sc.ℓ H1*M ∧ p1+2*Real.exp (-(qu sc.ℓ H1*M/8)) ≤ 1
/-- Proposition 9.11 (`prop:slab-vulnerable`): unconditional sample-law bounds and thresholds.
No conditional-on-E estimate occurs in this statement. -/
def PropSlabVulnerableStatement (W : World) : Prop :=
  ∀ sc t D0 H1 p1 M, SpatialAdmissible W sc → VulnerablePremises W sc t D0 H1 p1 M →
  ∀ (Ct : ℝ), Skeleton.LemSlabInsertionHolds W sc t Ct →
  ∀ d q, Standing W sc d q → q.t = t → q.M = M → D0 ≤ q.D d →
    Cint*q.m*M*Ct*(q.D d)^(-(1/4 : ℝ)) ≤ 1/2 →
    1 ≤ q.m → (q.m : ℝ)*M ≤ sc.ℓ*q.D d/2 →
    (match d with | .torus => 2000 ≤ q.K | .box Ω => W.KOmega Ω 64 ≤ q.K) →
    (W.slab sc d q).JointBound (W.slab sc d q).P H1 p1 →
    let S := W.slab sc d q
    let u := qu sc.ℓ H1
    let mst := mstar u M
    4 ≤ mst ∧ (mst : ℝ)+2 < u*M/2 ∧ (M : ℝ)/mst ≤ 8/u ∧
    (∀ a ∈ Finset.Icc 1 q.m, ∀ F : Finset S.Cell,
      S.P {s | (F : Set S.Cell) ⊆ S.vulnerable mst a (S.state s)} ≤
        ENNReal.ofReal ((p1+Real.exp (-(u*M/8)))^F.card)) ∧
    (∀ a ∈ Finset.Icc 1 q.m, ∀ b ∈ Finset.Icc 1 q.m, a ≠ b → ∀ F : Finset S.Cell,
      S.P {s | (F : Set S.Cell) ⊆ S.vulnerable mst a (S.state s) ∪ S.vulnerable mst b (S.state s)} ≤
        ENNReal.ofReal ((p1+2*Real.exp (-(u*M/8)))^F.card))
end SFLean.SkeletonB

module

public import SFLean.Full.Torus.InsertionNodes
public import SFLean.Imports.SkeletonB.Ch09

@[expose] public section

/-! Useful rows, sampling without replacement, and unconditional vulnerable-site bounds. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def confined (p : SlabParams) (v : Cell p) (ω : RowPath p) : Prop :=
  ∃ z : C(Time,R3), isLift (side p) ω z ∧ ∀ s, ‖z s-cellCenter p v‖ ≤ 10
def sourceEligible (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p) : Prop :=
  inCell p v (s.1.1 i) ∧
  torusDistance (side p) (s.1.2 (s.2.1.val i)) (project (side p) (cellCenter p v)) ≤ 3 ∧
  (∀ k, k ≠ i → s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)) ∧
  (∀ l, l ≠ s.2.1.val i → s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)) ∧
  regular p (pathOf p s i) ∧ confined p v (pathOf p s i)
def sourceRows (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (Row p) :=
  Finset.univ.filter (sourceEligible p s v)
def glueTrial (p : SlabParams) (b c : C(Time,R3)) : RowPath p :=
  Classical.epsilon (fun ω => ∀ s : Time, ω s =
    if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s)))
def trialLaw (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p)
    (u : R3) : Measure (RowPath p) :=
  ((normalizedHalfBridge p (nearestLift p (cellCenter p v) (s.1.1 i)) u).prod
    (normalizedHalfBridge p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))))).map
      (fun b => glueTrial p b.1 b.2)
def cutoffSuccess (p : SlabParams) (v : Cell p) (ω : RowPath p) : Prop :=
  regular p ω ∧ confined p v ω
def obstacleSuccess (p : SlabParams) (s : SlabSample p) (i : Row p) (ω : RowPath p) : Prop :=
  ∀ k, k ≠ i → ∀ t : Time, r p < torusDistance (side p) (ω t) (pathOf p s k t)
def trialSuccess (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p)
    (ω : RowPath p) : Prop := cutoffSuccess p v ω ∧ obstacleSuccess p s i ω
def failureSum (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (success : Row p → RowPath p → Prop) : ℝ≥0∞ :=
  ∑ i ∈ sourceRows p s v, ∑ w ∈ targets p v,
    ∫⁻ u in cellBox p w, (trialLaw p s v i u) {ω | ¬ success i ω} ∂euclideanLebesgue
def useful (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p) : Prop :=
  sourceEligible p s v i ∧ ∀ w ∈ targets p v,
    ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (cellBox p w))
      {u | ENNReal.ofReal (0.9 : ℝ) ≤ (trialLaw p s v i u) {ω | trialSuccess p s v i ω}}
def usefulRows (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (Row p) :=
  Finset.univ.filter (useful p s v)
def UsefulAt (p : SlabParams) (H : ℝ) : Prop :=
  ∀ s, validSample p s → ∀ v, certificate p H v s →
    p.sc.ℓ*D p/2 ≤ ((sourceRows p s v).card : ℝ) ∧
    0.9*((sourceRows p s v).card : ℝ) ≤ ((usefulRows p s v).card : ℝ) ∧
    (occupancy p (initial p s) v : ℝ) ≤ H*D p
def SourceEligibleCountStatement : Prop :=
  RegularToHalfStatement → ∀ p, standing p → ∀ H > 0, ∀ s, validSample p s →
    ∀ v, certificate p H v s →
      p.sc.ℓ*D p/2 ≤ ((sourceRows p s v).card : ℝ) ∧
      sourceRows p s v ⊆ eligibleRows p s v ∧
      ((eligibleRows p s v).card : ℝ) ≤ H*D p
def TrialBorelStatement : Prop :=
  ∀ p, standing p → ∀ v i,
    MeasurableSet {z : SlabSample p × RowPath p | trialSuccess p z.1 v i z.2} ∧
    (∀ A : Set (RowPath p), MeasurableSet A →
      Measurable (fun z : SlabSample p × R3 => trialLaw p z.1 v i z.2 A))
def FreeTrialCutoffStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∃ Ct ≥ (0 : ℝ),
    ∀ p, standing p → p.sc = sc → p.t.val = t →
    ∀ s, validSample p s → ∀ v,
      failureSum p s v (fun _ ω => cutoffSuccess p v ω) ≤
        ENNReal.ofReal ((C*Real.exp (-c/t)+Ct*D p^(-12 : ℝ))*(sourceRows p s v).card)
def AveragedObstacleStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  ∃ C > 0, ∀ p, standing p → p.sc = sc → ∀ H > 0, ∀ s, validSample p s →
    ∀ v, certificate p H v s →
      failureSum p s v (fun i ω => cutoffSuccess p v ω → obstacleSuccess p s i ω) ≤
        ENNReal.ofReal (C*H*p.α*(p.t.val+D p^(-1/4 : ℝ))*(sourceRows p s v).card)
def SmallFailureAt (p : SlabParams) (H : ℝ) : Prop :=
  ∀ s, validSample p s → ∀ v, certificate p H v s →
    failureSum p s v (fun i ω => trialSuccess p s v i ω) ≤
      ENNReal.ofReal ((1/10000 : ℝ)*(sourceRows p s v).card)
def SmallTimeFailureStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  FreeTrialCutoffStatement sc → AveragedObstacleStatement sc → TrialBorelStatement →
    ∀ H > 0, ∃ tbar ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D0 > 2,
        ∀ p, standing p → p.sc = sc → p.t.val = t → D0 ≤ D p → SmallFailureAt p H
def UsefulMarkovStatement : Prop :=
  SourceEligibleCountStatement → RegularToHalfStatement → TrialBorelStatement →
  ∀ p, standing p → ∀ H > 0, SmallFailureAt p H → UsefulAt p H
def DeterministicUsefulnessStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  ∀ H > 0, ∃ tbar ∈ Ioc (0 : ℝ) 1,
    ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D0 > 2,
      ∀ p, standing p → p.sc = sc → p.t.val = t → D0 ≤ D p → UsefulAt p H

theorem assemble_usefulness (sc : SFLean.Skeleton.Spatial)
    (hfree : FreeTrialCutoffStatement sc) (hobs : AveragedObstacleStatement sc)
    (hb : TrialBorelStatement) (hcount : SourceEligibleCountStatement)
    (hhalf : RegularToHalfStatement) (hsmall : SmallTimeFailureStatement sc)
    (hmarkov : UsefulMarkovStatement) : DeterministicUsefulnessStatement sc := by
  intro H hH
  obtain ⟨tb,htb,hD⟩ := hsmall hfree hobs hb H hH
  refine ⟨tb,htb,?_⟩
  intro t ht
  obtain ⟨D0,hD0,hsmall'⟩ := hD t ht
  exact ⟨D0,hD0,fun p hs hsc ht' hden =>
    hmarkov hcount hhalf hb p hs H hH (hsmall' p hs hsc ht' hden)⟩

def HypergeometricLaplaceStatement : Prop :=
  ∀ (n M : ℕ) [ms : MeasurableSpace (Finset (Fin n))], ms = ⊤ →
    ∀ (μ : Measure (Finset (Fin n))) (marks : Finset (Fin n)) (f : ℝ),
    IsProbabilityMeasure μ → M ≤ n → f ∈ Ioc (0 : ℝ) 1 → f*n ≤ (marks.card : ℝ) →
    (∀ᵐ U ∂μ, U.card = M) →
    (∀ U : Finset (Fin n), U.card = M → μ {U} = (Nat.choose n M : ℝ≥0∞)⁻¹) →
      (∫⁻ U, ENNReal.ofReal (Real.exp (-Real.log 2*(U ∩ marks).card)) ∂μ) ≤
        ENNReal.ofReal ((1-f/2)^M)
def HypergeometricChernoffStatement : Prop :=
  HypergeometricLaplaceStatement → SFLean.SkeletonB.LemSlabHypergeometricStatement
def BlockUniformStatement : Prop :=
  ∀ p, standing p → ∀ s v, p.m*p.M ≤ (eligibleRows p s v).card →
    ∀ a ∈ Finset.Icc 1 p.m, ∀ U : Finset (Row p),
      U ⊆ eligibleRows p s v → U.card = p.M →
      (listLaw p s v) {L | (((L.entries.drop ((a-1)*p.M)).take p.M).toFinset) = U} =
        (Nat.choose (eligibleRows p s v).card p.M : ℝ≥0∞)⁻¹
def usefulCount (p : SlabParams) (s : SlabSample p) (L : Allocation p) (a : ℕ) (v : Cell p) : ℕ :=
  ((groupRows p L a v) ∩ usefulRows p s v).card
def shortage (p : SlabParams) (H : ℝ) (s : SlabSample p) (L : Allocation p) (a : ℕ) (v : Cell p) : Prop :=
  (usefulCount p s L a v : ℝ) < qu p H*p.M/2
def UsefulAccessibleStatement : Prop :=
  RegularToHalfStatement → ∀ p, standing p → ∀ z, selected p z →
    ∀ v i, i ∈ retained p z.2 → useful p z.1 v i →
      accessible p (expose p z) i (z.1.2.1.val i)
def ConditionalShortageStatement : Prop :=
  BlockUniformStatement → SFLean.SkeletonB.LemSlabHypergeometricStatement →
  ∀ p, standing p → ∀ H > 0, UsefulAt p H →
    (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 →
    ∀ s, validSample p s → ∀ v, certificate p H v s → ∀ a ∈ Finset.Icc 1 p.m,
      (allocationLaw p s) {L | shortage p H s L a v} ≤
        ENNReal.ofReal (Real.exp (-qu p H*p.M/8))
def VulnerableDominationStatement : Prop :=
  UsefulAccessibleStatement → RegularToHalfStatement →
  ∀ p, standing p → ∀ H > 0, UsefulAt p H → 16 ≤ qu p H*p.M →
    ∀ z, selected p z → ∀ a ∈ Finset.Icc 1 p.m, ∀ v,
      v ∈ vulnerable p (mstar p H) a z →
        ¬ certificate p H v z.1 ∨ shortage p H z.1 z.2 a v
def conditionalJointShortage : Prop :=
  ∀ p, standing p → ∀ H > 0, UsefulAt p H → (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 →
  ∀ s, validSample p s → ∀ A : Finset (Cell p), (∀ v ∈ A, certificate p H v s) →
  ∀ g : Cell p → ℕ, (∀ v ∈ A, g v ∈ Finset.Icc 1 p.m) →
    (allocationLaw p s) {L | ∀ v ∈ A, shortage p H s L (g v) v} ≤
      ENNReal.ofReal (Real.exp (-qu p H*p.M/8)^A.card)
def ConditionalCellProductStatement : Prop :=
  ConditionalShortageStatement → BlockUniformStatement →
  SFLean.SkeletonB.LemSlabHypergeometricStatement → conditionalJointShortage
def VulnerableAt (p : SlabParams) (H b : ℝ) : Prop :=
  (∀ a ∈ Finset.Icc 1 p.m, ∀ A : Finset (Cell p),
    (markedSlab p) {z | A ⊆ vulnerable p (mstar p H) a z} ≤
      ENNReal.ofReal ((b+Real.exp (-qu p H*p.M/8))^A.card)) ∧
  (∀ a ∈ Finset.Icc 1 p.m, ∀ b' ∈ Finset.Icc 1 p.m, a ≠ b' → ∀ A : Finset (Cell p),
    (markedSlab p) {z | A ⊆ vulnerable p (mstar p H) a z ∪ vulnerable p (mstar p H) b' z} ≤
      ENNReal.ofReal ((b+2*Real.exp (-qu p H*p.M/8))^A.card))
def CorrelatedCertificateExpansionStatement : Prop :=
  conditionalJointShortage → VulnerableDominationStatement → UsefulAccessibleStatement →
  RegularToHalfStatement → SlabProbabilityStatement →
  ∀ p, standing p → ∀ H > 0, ∀ b ∈ Ioo (0 : ℝ) 1, UsefulAt p H →
    (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 → 16 ≤ qu p H*p.M → jointBound p H b → VulnerableAt p H b

theorem assemble_vulnerable (hu : BlockUniformStatement)
    (hl : HypergeometricLaplaceStatement) (hc : HypergeometricChernoffStatement)
    (hs : ConditionalShortageStatement) (hp : ConditionalCellProductStatement)
    (ha : UsefulAccessibleStatement) (hh : RegularToHalfStatement)
    (hd : VulnerableDominationStatement) (hprob : SlabProbabilityStatement)
    (hexpand : CorrelatedCertificateExpansionStatement) :
    ∀ p, standing p → ∀ H > 0, ∀ b ∈ Ioo (0 : ℝ) 1, UsefulAt p H →
      (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 → 16 ≤ qu p H*p.M → jointBound p H b → VulnerableAt p H b := by
  exact hexpand (hp hs hu (hc hl)) hd ha hh hprob

end SFLean.Full.Torus

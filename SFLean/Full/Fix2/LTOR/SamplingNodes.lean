module

public import SFLean.Full.Fix2.LTOR.Events
public import SFLean.Full.Torus.SamplingNodes
public import SFLean.Full.Fix2.LTOR.Spatial

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def trialLawV2 (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p)
    (u : R3) : Measure (RowPath p) :=
  ((normalizedHalfBridge p (nearestLift p (cellCenter p v) (s.1.1 i)) u).prod
    (normalizedHalfBridge p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))))).map
      (fun b => glueTrial p b.1 b.2)

def failureSumV2 (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (success : Row p → RowPath p → Prop) : ℝ≥0∞ :=
  ∑ i ∈ sourceRows p s v, ∑ w ∈ targets p v,
    ∫⁻ u in targetBoxV2 p v w, (trialLawV2 p s v i u) {ω | ¬ success i ω} ∂euclideanLebesgue

def usefulV2 (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p) : Prop :=
  sourceEligible p s v i ∧ ∀ w ∈ targets p v,
    ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (targetBoxV2 p v w))
      {u | ENNReal.ofReal (0.9 : ℝ) ≤ (trialLawV2 p s v i u) {ω | trialSuccess p s v i ω}}

def usefulRowsV2 (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (Row p) :=
  Finset.univ.filter (usefulV2 p s v)

def UsefulAtV2 (p : SlabParams) (H : ℝ) : Prop :=
  ∀ s, validSample p s → ∀ v, certificate p H v s →
    p.sc.ℓ*D p/2 ≤ ((sourceRows p s v).card : ℝ) ∧
    0.9*((sourceRows p s v).card : ℝ) ≤ ((usefulRowsV2 p s v).card : ℝ) ∧
    (occupancy p (initial p s) v : ℝ) ≤ H*D p

def TrialBorelStatementV2 : Prop :=
  ∀ p, standing p → ∀ v i,
    MeasurableSet {z : SlabSample p × RowPath p | trialSuccess p z.1 v i z.2} ∧
    (∀ A : Set (RowPath p), MeasurableSet A →
      Measurable (fun z : SlabSample p × R3 => trialLawV2 p z.1 v i z.2 A))

def FreeTrialCutoffStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∃ Ct ≥ (0 : ℝ),
    ∀ p, standing p → p.sc = sc → p.t.val = t →
    ∀ s, validSample p s → ∀ v,
      failureSumV2 p s v (fun _ ω => cutoffSuccess p v ω) ≤
        ENNReal.ofReal ((C*Real.exp (-c/t)+Ct*D p^(-12 : ℝ))*(sourceRows p s v).card)

def AveragedObstacleStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  ∃ C > 0, ∀ p, standing p → p.sc = sc → ∀ H > 0, ∀ s, validSample p s →
    ∀ v, certificate p H v s →
      failureSumV2 p s v (fun i ω => cutoffSuccess p v ω → obstacleSuccess p s i ω) ≤
        ENNReal.ofReal (C*H*p.α*(p.t.val+D p^(-1/4 : ℝ))*(sourceRows p s v).card)

def SmallFailureAtV2 (p : SlabParams) (H : ℝ) : Prop :=
  ∀ s, validSample p s → ∀ v, certificate p H v s →
    failureSumV2 p s v (fun i ω => trialSuccess p s v i ω) ≤
      ENNReal.ofReal ((1/10000 : ℝ)*(sourceRows p s v).card)

def SmallTimeFailureStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc →
  FreeTrialCutoffStatementV2 sc → AveragedObstacleStatementV2 sc → TrialBorelStatementV2 →
    ∀ H > 0, ∃ tbar ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D0 > 2,
        ∀ p, standing p → p.sc = sc → p.t.val = t → D0 ≤ D p → SmallFailureAtV2 p H

def UsefulMarkovStatementV2 : Prop :=
  SourceEligibleCountStatement → RegularToHalfStatement → TrialBorelStatementV2 →
  ∀ p, standing p → ∀ H > 0, SmallFailureAtV2 p H → UsefulAtV2 p H

def DeterministicUsefulnessStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc →
  ∀ H > 0, ∃ tbar ∈ Ioc (0 : ℝ) 1,
    ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D0 > 2,
      ∀ p, standing p → p.sc = sc → p.t.val = t → D0 ≤ D p → UsefulAtV2 p H

theorem assemble_usefulness_v2 (sc : SFLean.Skeleton.Spatial)
    (hfree : FreeTrialCutoffStatementV2 sc) (hobs : AveragedObstacleStatementV2 sc)
    (hb : TrialBorelStatementV2) (hcount : SourceEligibleCountStatement)
    (hhalf : RegularToHalfStatement) (hsmall : SmallTimeFailureStatementV2 sc)
    (hmarkov : UsefulMarkovStatementV2) : DeterministicUsefulnessStatementV2 sc := by
  intro hsc H hH
  obtain ⟨tb,htb,hD⟩ := hsmall hsc hfree hobs hb H hH
  refine ⟨tb,htb,?_⟩
  intro t ht
  obtain ⟨D0,hD0,hsmall'⟩ := hD t ht
  exact ⟨D0,hD0,fun p hs hsc ht' hden =>
    hmarkov hcount hhalf hb p hs H hH (hsmall' p hs hsc ht' hden)⟩

def usefulCountV2 (p : SlabParams) (s : SlabSample p) (L : Allocation p) (a : ℕ) (v : Cell p) : ℕ :=
  ((groupRows p L a v) ∩ usefulRowsV2 p s v).card

def shortageV2 (p : SlabParams) (H : ℝ) (s : SlabSample p) (L : Allocation p) (a : ℕ) (v : Cell p) : Prop :=
  (usefulCountV2 p s L a v : ℝ) < qu p H*p.M/2

def UsefulAccessibleStatementV2 : Prop :=
  RegularToHalfStatement → ∀ p, standing p → ∀ z, selected p z →
    ∀ v i, i ∈ retained p z.2 → usefulV2 p z.1 v i →
      accessibleV2 p (expose p z) i (z.1.2.1.val i)

def ConditionalShortageStatementV2 : Prop :=
  BlockUniformStatement → SFLean.SkeletonB.LemSlabHypergeometricStatement →
  ∀ p, standing p → ∀ H > 0, UsefulAtV2 p H →
    (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 →
    ∀ s, validSample p s → ∀ v, certificate p H v s → ∀ a ∈ Finset.Icc 1 p.m,
      (allocationLaw p s) {L | shortageV2 p H s L a v} ≤
        ENNReal.ofReal (Real.exp (-qu p H*p.M/8))

def VulnerableDominationStatementV2 : Prop :=
  UsefulAccessibleStatementV2 → RegularToHalfStatement →
  ∀ p, standing p → ∀ H > 0, UsefulAtV2 p H → 16 ≤ qu p H*p.M →
    ∀ z, selected p z → ∀ a ∈ Finset.Icc 1 p.m, ∀ v,
      v ∈ vulnerableV2 p (mstar p H) a z →
        ¬ certificate p H v z.1 ∨ shortageV2 p H z.1 z.2 a v

def conditionalJointShortageV2 : Prop :=
  ∀ p, standing p → ∀ H > 0, UsefulAtV2 p H → (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 →
  ∀ s, validSample p s → ∀ A : Finset (Cell p), (∀ v ∈ A, certificate p H v s) →
  ∀ g : Cell p → ℕ, (∀ v ∈ A, g v ∈ Finset.Icc 1 p.m) →
    (allocationLaw p s) {L | ∀ v ∈ A, shortageV2 p H s L (g v) v} ≤
      ENNReal.ofReal (Real.exp (-qu p H*p.M/8)^A.card)

def ConditionalCellProductStatementV2 : Prop :=
  ConditionalShortageStatementV2 → BlockUniformStatement →
  SFLean.SkeletonB.LemSlabHypergeometricStatement → conditionalJointShortageV2

def VulnerableAtV2 (p : SlabParams) (H b : ℝ) : Prop :=
  (∀ a ∈ Finset.Icc 1 p.m, ∀ A : Finset (Cell p),
    (markedSlab p) {z | A ⊆ vulnerableV2 p (mstar p H) a z} ≤
      ENNReal.ofReal ((b+Real.exp (-qu p H*p.M/8))^A.card)) ∧
  (∀ a ∈ Finset.Icc 1 p.m, ∀ b' ∈ Finset.Icc 1 p.m, a ≠ b' → ∀ A : Finset (Cell p),
    (markedSlab p) {z | A ⊆ vulnerableV2 p (mstar p H) a z ∪ vulnerableV2 p (mstar p H) b' z} ≤
      ENNReal.ofReal ((b+2*Real.exp (-qu p H*p.M/8))^A.card))

def CorrelatedCertificateExpansionStatementV2 : Prop :=
  conditionalJointShortageV2 → VulnerableDominationStatementV2 → UsefulAccessibleStatementV2 →
  RegularToHalfStatement → SlabProbabilityStatement →
  ∀ p, standing p → ∀ H > 0, ∀ b ∈ Ioo (0 : ℝ) 1, UsefulAtV2 p H →
    (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 → 16 ≤ qu p H*p.M → jointBound p H b → VulnerableAtV2 p H b

theorem assemble_vulnerable_v2 (hu : BlockUniformStatement)
    (hl : HypergeometricLaplaceStatement) (hc : HypergeometricChernoffStatement)
    (hs : ConditionalShortageStatementV2) (hp : ConditionalCellProductStatementV2)
    (ha : UsefulAccessibleStatementV2) (hh : RegularToHalfStatement)
    (hd : VulnerableDominationStatementV2) (hprob : SlabProbabilityStatement)
    (hexpand : CorrelatedCertificateExpansionStatementV2) :
    ∀ p, standing p → ∀ H > 0, ∀ b ∈ Ioo (0 : ℝ) 1, UsefulAtV2 p H →
      (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 → 16 ≤ qu p H*p.M → jointBound p H b → VulnerableAtV2 p H b := by
  exact hexpand (hp hs hu (hc hl)) hd ha hh hprob

end SFLean.Full.Fix2.LTOR

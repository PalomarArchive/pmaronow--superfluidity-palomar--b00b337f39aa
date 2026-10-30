module

public import SFLean.Full.Routes.EnvironmentNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def FirstRepeatSplitStatement : Prop :=
  ∀ K (P : List (Cell K)), validPeriod K → closed P → P ≠ [] →
    ∀ i j rest, repeats (P ++ P.take 1) = (i,j) :: rest →
    let W := P ++ P.take 1
    let c := (W.drop i).take (j-i)
    let Q := (W.take (i+1) ++ W.drop (j+1)).dropLast
    i < j ∧ j ≤ P.length ∧ closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧
    Q.length < P.length ∧ closed Q ∧ (edges c ++ edges Q).Perm (edges P)

def HomologyLengthStatement : Prop :=
  ∀ K, 3 ≤ K → ∀ P : List (Cell K), closed P →
    K * (homology P 0).natAbs ≤ P.length

def OrderedFirstMeanDerivationStatement : Prop := OrderedMomentStepStatement → OrderedFirstMeanStatement

def PerturbationBoundsStatement : Prop :=
  ∀ n (ω : Noise) j s, s ≤ n →
    |(perturb n ω j s : ℝ)| ≤ (min s (n-s):ℕ)/16 + 1 ∧
    (s < n → |perturb n ω j (s+1)-perturb n ω j s| ≤ 1)

def ExponentialSeriesStatement : Prop :=
  ∀ Rc : ℕ, 1 ≤ Rc → Summable (fun r : ℕ => (2*(r:ℝ)+1)^2 * Real.exp (-(r:ℝ)/Rc))

def AffineRectangleStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ y : Fin 2 → ℝ, ∀ E : Set (Fin 2 → ℝ), MeasurableSet E →
    (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval))
      {t | (fun j => a*(2*(t j : ℝ)-1)+y j) ∈ E} ≤
      ENNReal.ofReal ((2*a)⁻¹)^2 * (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) E

def ResampledRectangleStatement : Prop :=
  ∀ u k l b : ℕ, 1 ≤ k → u ≤ b*2^l → (b+1)*2^l ≤ u+k →
    ∀ A : Set Noise, MeasurableSet[revealed u] A →
    ∀ E : Set (Fin 2 → ℝ), MeasurableSet E →
    noiseLaw (A ∩ transverse (u+k) ⁻¹' E) ≤
      ENNReal.ofReal ((2*cvel*(2:ℝ)^((3:ℝ)*l/4))⁻¹)^2 * noiseLaw A *
        (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) E

def FreshScaleBoundStatement : Prop :=
  ∀ k l : ℕ, 1 ≤ k → k ≤ 4*2^l →
    ((2*cvel*(2:ℝ)^((3:ℝ)*l/4))⁻¹)^2 ≤ cdensity^2*(k:ℝ)^(-(3:ℝ)/2)

def DyadicDensityDerivationStatement : Prop :=
  FreshBlockStatement → FreshScaleBoundStatement → ResampledRectangleStatement → DyadicDensityStatement

def UniformPeriodicIntervalStatement : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ a y : ℝ, 0 < a → 2*a ≤ K → ∀ w : ZMod K,
    (volume : Measure unitInterval) {t | ((⌊a*(2*(t:ℝ)-1)+y⌋ : ℤ) : ZMod K) = w} ≤
      ENNReal.ofReal (2/(2*a))

def DyadicLatticeDerivationStatement : Prop :=
  FreshAffineStatement → FreshScaleBoundStatement → DyadicDensityStatement →
    UniformPeriodicIntervalStatement → DyadicFloorStatement ∧ DyadicPeriodicStatement

def PeriodicIndependentPastStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (ν : Measure Ω), IsProbabilityMeasure ν →
    ∀ u k K, 1 ≤ k → k ≤ K → ∀ w : Fin 2 → ZMod K,
    let F := MeasurableSpace.comap (Prod.fst : Ω × Noise → Ω) m ⊔
      MeasurableSpace.comap (Prod.snd : Ω × Noise → Noise) (revealed u)
    ∀ᵐ ω ∂ν.prod noiseLaw, condExp F (ν.prod noiseLaw)
      (fun z => if (fun j => (⌊position z.2 j (u+k)⌋ : ZMod K)) = w then (1:ℝ) else 0) ω ≤
        4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)

def lowerBranch (H : ℕ) (x : Vertex) (ω : AreaSeed H) : List Vertex :=
  (areaSegment H x ω 0).dropLast ++ areaSegment H x ω 1

def upperBranch (H : ℕ) (x : Vertex) (ω : AreaSeed H) : List Vertex :=
  (areaSegment H x ω 2).dropLast ++ areaSegment H x ω 3

def AreaBranchSimplicityStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    (lowerBranch H x ω).Nodup ∧ (upperBranch H x ω).Nodup

def AreaBranchSeparationStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    cells (lowerBranch H x ω) ∩ cells (upperBranch H x ω) =
      {anchor H x ω 0,anchor H x ω 2}

def WindingLiftEndpointsStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ ω : WindingSeed K,
    openWalk (windingLift K ω) ∧
    (windingLift K ω).head? = some (windingBase K ω 0) ∧
    (windingLift K ω).getLast? = some
      (ofInt fun i => intCoord (windingBase K ω 0) i + if i = 0 then (K:ℤ) else 0)

def OpenProjectionHomologyStatement : Prop :=
  ∀ K : ℕ, 3 ≤ K → ∀ (a : Vertex) (W : List Vertex), openWalk W →
    W.head? = some a → W.getLast? = some
      (ofInt fun i => intCoord a i + if i = 0 then (K:ℤ) else 0) →
    closed (W.dropLast.map (project K)) ∧
      ∀ i : Fin 3, homology (W.dropLast.map (project K)) i = if i = 0 then 1 else 0

def AreaCorrectedClosedGoodStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    closed (areaCorrected H x B ω) ∧ cells (areaCorrected H x B ω) ⊆ Bᶜ

def AreaCorrectedLengthStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    (areaCorrected H x B ω).length ≤ 124*(H/64)

def AreaCorrectedAreaStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    2*(H/64:ℕ)^2 ≤ area (areaCorrected H x B ω)

theorem areaTotalCost (hg : AreaCorrectedClosedGoodStatement) (hl : AreaCorrectedLengthStatement)
    (ha : AreaCorrectedAreaStatement) : AreaTotalCostStatement := by
  intro H hH x B ω hp
  exact ⟨(hg H hH x B ω hp).1,(hg H hH x B ω hp).2,hl H hH x B ω hp,ha H hH x B ω hp⟩

def SingleSpliceDerivationStatement : Prop :=
  AreaRemovedArcStatement → ShellPathStatement → AreaIsoperimetricStatement →
    AreaSuffixInvariantStatement → AreaSingleSpliceStatement

def AreaAccumulationStatement : Prop :=
  AreaDetourTerminationStatement → AreaSuffixInvariantStatement → AreaSingleSpliceStatement →
    AreaNominalAreaStatement → AreaCorrectedLengthStatement ∧ AreaCorrectedAreaStatement

def StabilityChargeAssemblyStatement : Prop :=
  NominalPairInjectionStatement → NewCellLocalizationStatement → NeighborhoodChargeStatement → AllFieldChargeStatement

def ActivityAssemblyStatement : Prop :=
  AnimalActivityCountStatement → SoftGeometricSeriesStatement → ActivitySoftBoundStatement

def RejectionNumericalStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1/1458 →
    (∀ K : ℕ, 20 ≤ K → 3*(K:ℝ)*(729*p)^(K/20) ≤ C*p) ∧
    Summable (fun m : ℕ => ((m+1:ℝ)^2)*(729*p)^(m+1)) ∧
    Summable (fun m : ℕ => (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) ∧
    (∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1)) ≤ C*p ∧
    (∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) ≤ C*p

end SFLean.Full.Routes

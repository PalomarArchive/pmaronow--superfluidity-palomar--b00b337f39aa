module

public import SFLean.Full.Routes.RoutingData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def metricLaws (K : ℕ) : Prop :=
  (∀ x : Cell K, dist x x = 0) ∧
  (∀ x y : Cell K, dist x y = dist y x) ∧
  (∀ x y z : Cell K, dist x z ≤ dist x y + dist y z) ∧
  (∀ x y : Cell K, dist x y = 0 ↔ x = y) ∧
  (∀ x y : Cell K, face x y → dist x y = 1 ∧ face y x)

def IntegerMetricStatement : Prop := metricLaws 0
def PeriodicMetricStatement : Prop := ∀ K, 3 ≤ K → metricLaws K

def BallCountStatement : Prop :=
  ∀ K, validPeriod K → ∀ r (x : Cell K) (F : Finset (Cell K)),
    (∀ y ∈ F, dist x y ≤ r) → F.card ≤ (2*r+1)^3

def ComponentSpanStatement : Prop :=
  ∀ K r (F : Finset (Cell K)), validPeriod K → connected r (F : Set (Cell K)) →
    ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ r*(F.card-1)

def ComponentPartitionStatement : Prop :=
  ∀ K r (B : Set (Cell K)), validPeriod K →
    (∀ x ∈ B, x ∈ component r B x) ∧
    (∀ x ∈ B, component r B x ⊆ B) ∧
    (∀ x ∈ B, ∀ y ∈ component r B x, component r B y = component r B x) ∧
    (∀ x ∈ B, connected r (component r B x))

def CycleStepPartitionStatement : Prop :=
  ∀ K (P : List (Cell K)), validPeriod K → closed P →
    ((cycles P).flatMap edges).Perm (edges P) ∧
    (∀ c ∈ cycles P, closed c ∧ c.Nodup ∧ 2 ≤ c.length ∧ cells c ⊆ cells P) ∧
    ((cycles P).map List.length).sum = P.length

def CycleFunctionalsStatement : Prop :=
  (∀ K (P : List (Cell K)), 3 ≤ K → closed P → ∀ i,
    homology P i = ((cycles P).map fun c => homology c i).sum) ∧
  (∀ P : List Vertex, closed P → area P = ((cycles P).map area).sum) ∧
  (∀ P : List Vertex, closed P → P.length = 2 → area P = 0) ∧
  (∀ K (P : List (Cell K)), 3 ≤ K → closed P → P.length = 2 →
    ∀ i, homology P i = 0)

def CanonicalRotationStatement : Prop :=
  ∀ K (P : List (Cell K)), validPeriod K → closed P → P.Nodup → 3 ≤ P.length →
    isRoute (canonical P) ∧ (canonical P).length = P.length ∧
    cells (canonical P) = cells P ∧
    (∀ i, homology (canonical P) i = homology P i)

def AreaRotationStatement : Prop :=
  ∀ P : List Vertex, closed P → area (canonical P) = area P

def AreaIntegrationByPartsStatement : Prop :=
  ∀ P : List Vertex, closed P →
    area P = -((edges P).map fun e => (intCoord e.1 1 : ℝ) *
      ((intCoord e.2 0 : ℝ)-(intCoord e.1 0 : ℝ))).sum

def variation (P : List Vertex) (i : Fin 3) : ℕ :=
  ((edges P).map fun e => (intCoord e.2 i-intCoord e.1 i).natAbs).sum

def CoordinateVariationStatement : Prop :=
  ∀ P : List Vertex, closed P →
    variation P 0 + variation P 1 ≤ P.length ∧
    (∀ x ∈ P, ∀ y ∈ P, 2 * |intCoord x 0-intCoord y 0| ≤ variation P 0)

def AreaVariationStatement : Prop :=
  ∀ P : List Vertex, closed P →
    |area P| ≤ (variation P 0 : ℝ) * variation P 1 / 4

def AreaIsoperimetricStatement : Prop :=
  ∀ P : List Vertex, closed P → |area P| ≤ (P.length : ℝ)^2/16

def LargeAreaCycleStatement : Prop :=
  ∀ P : List Vertex, closed P → 0 < area P →
    ∃ c ∈ cycles P, 16 * area P ^ 2 / (P.length : ℝ)^2 ≤ area c

def ShellBoundsStatement : Prop :=
  ∀ C : Finset Vertex, connected 1 (C : Set Vertex) →
    fill C ⊆ coordinateBox C ∧ (shell C).Finite ∧ (shell C).ncard ≤ 26*C.card

def ShellConnectivityStatement : Prop :=
  ∀ C : Finset Vertex, connected 1 (C : Set Vertex) →
    ∀ x ∈ shell C, ∀ y ∈ shell C, nnReach (shell C) x y

def ShellGoodStatement : Prop :=
  ∀ B C : Set Vertex, isComponent 1 B C → shell C ⊆ Bᶜ

def ShellPathStatement : Prop :=
  ∀ C : Finset Vertex, connected 1 (C : Set Vertex) →
    ∀ a ∈ shell C, ∀ b ∈ shell C,
    pathIn (shell C) a b (shellPath C a b) ∧ (shellPath C a b).length ≤ 26*C.card

def SmallLiftStatement : Prop :=
  ∀ K r (C : Finset (Cell K)), 1 ≤ r → 2*r < K → r*C.card < K →
    connected r (C : Set (Cell K)) → ∀ a : Vertex, project K a ∈ C →
    let D := component r (project K ⁻¹' (C : Set (Cell K))) a
    D.Finite ∧ Set.BijOn (project K) D C ∧
    ∀ x ∈ D, ∀ y ∈ D, ∀ i, |intCoord x i-intCoord y i| ≤ r*(C.card-1)

def periodShift (K : ℕ) (t x : Vertex) : Vertex :=
  ofInt fun i => intCoord x i + (K : ℤ)*intCoord t i

def LiftClassificationStatement : Prop :=
  ∀ K r (C : Finset (Cell K)), 1 ≤ r → 2*r < K → r*C.card < K →
    connected r (C : Set (Cell K)) → ∀ a : Vertex, project K a ∈ C →
    ∀ D : Set Vertex, isComponent r (project K ⁻¹' (C : Set (Cell K))) D →
    ∃ t : Vertex, D = periodShift K t '' component r (project K ⁻¹' (C : Set (Cell K))) a

def LiftFieldComponentStatement : Prop :=
  ∀ K (B : Set (Cell K)) (C : Finset (Cell K)), 3 ≤ K → C.card < K →
    isComponent 1 B C → ∀ D : Set Vertex,
    isComponent 1 (project K ⁻¹' (C : Set (Cell K))) D →
    isComponent 1 (project K ⁻¹' B) D

def animalFamily {K : ℕ} (r m : ℕ) (x : Cell K) : Set (Finset (Cell K)) :=
  {F | F.card = m ∧ x ∈ F ∧ connected r (F : Set (Cell K))}

def AnimalTraceStatement : Prop :=
  ∀ K r m (x : Cell K), validPeriod K → 1 ≤ r → 1 ≤ m →
    ∀ F ∈ animalFamily r m x, ∃ W : List (Cell K),
    W.length = 2*(m-1)+1 ∧ W.head? = some x ∧ W.getLast? = some x ∧
    cells W = (F : Set (Cell K)) ∧
    ∀ i, i+1 < W.length → rangeAdj r (atCell W i) (atCell W (i+1))

def traceFamily {K : ℕ} (r n : ℕ) (x : Cell K) : Set (List (Cell K)) :=
  {W | W.length = n+1 ∧ W.head? = some x ∧
    ∀ i, i+1 < W.length → rangeAdj r (atCell W i) (atCell W (i+1))}

def TraceCodingStatement : Prop :=
  ∀ K r n (x : Cell K), validPeriod K →
    ∃ code : traceFamily r n x → (Fin n → Fin ((2*r+1)^3)), Function.Injective code

def AnimalCountStatement : Prop :=
  ∀ K r m (x : Cell K), validPeriod K → 1 ≤ r → 1 ≤ m →
    (animalFamily r m x).Finite ∧ (animalFamily r m x).ncard ≤ (2*r+1)^(6*(m-1))

def atLeast {K : ℕ} (m : ℕ) (C : Set (Cell K)) : Prop :=
  ∃ F : Finset (Cell K), (F : Set (Cell K)) ⊆ C ∧ m ≤ F.card

def SubanimalStatement : Prop :=
  ∀ K r m (B : Set (Cell K)) (x : Cell K), validPeriod K → 1 ≤ r → 1 ≤ m →
    x ∈ B → atLeast m (component r B x) →
    ∃ F ∈ animalFamily r m x, (F : Set (Cell K)) ⊆ B

def AnimalTailStatement : Prop :=
  ∀ K r m (x : Cell K) (ν : Measure (Cell K → Bool)) (p : ℝ),
    validPeriod K → 1 ≤ r → 1 ≤ m → IsProbabilityMeasure ν → 0 ≤ p → fieldRare ν p →
    ν {B | B x = true ∧ atLeast m (component r {y | B y = true} x)} ≤
      ENNReal.ofReal (((2*r+1:ℕ)^6 * p)^m)

def InfiniteComponentNullStatement : Prop :=
  ∀ K r (x : Cell K) (ν : Measure (Cell K → Bool)) (p : ℝ),
    validPeriod K → 1 ≤ r → IsProbabilityMeasure ν → 0 ≤ p →
    (2*r+1:ℕ)^6 * p < 1 → fieldRare ν p →
    ν {B | B x = true ∧ (component r {y | B y = true} x).Infinite} = 0

def ExploredAgreementStatement : Prop :=
  ∀ K (P : List (Cell K)) (B B' : Set (Cell K)), validPeriod K → closed P →
    (∀ x ∈ explored B P, x ∈ B ↔ x ∈ B') →
    metComponents B' P = metComponents B P ∧ explored B' P = explored B P

def MetricPackageStatement : Prop :=
  IntegerMetricStatement ∧ PeriodicMetricStatement ∧ BallCountStatement ∧
    ComponentPartitionStatement ∧ ComponentSpanStatement

def AreaPackageStatement : Prop := AreaIsoperimetricStatement ∧ LargeAreaCycleStatement

theorem areaPackage (hi : AreaIsoperimetricStatement) (hc : LargeAreaCycleStatement) :
    AreaPackageStatement := ⟨hi,hc⟩

end SFLean.Full.Routes

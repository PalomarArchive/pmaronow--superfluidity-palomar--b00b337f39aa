module

public import SFLean.Full.Routes.NominalNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def windingPass (K : ℕ) (B : Set (Cell K)) (ω : WindingSeed K) : Prop :=
  windingSizeOK K B (winding K ω) ∧ windingFillOK K B (winding K ω) (windingBase K ω 0)

def areaPass (H : ℕ) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H) : Prop :=
  budgetOK (H/64) B (polygon H x ω) ∧ anchorsOK H x ω B

def WindingDetourTerminationStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ B (ω : WindingSeed K), windingPass K B ω →
    let W := detour (project K ⁻¹' B) (windingLift K ω)
    openWalk W ∧ W.head? = (windingLift K ω).head? ∧
    W.getLast? = (windingLift K ω).getLast? ∧ cells W ⊆ (project K ⁻¹' B)ᶜ

def WindingDetourSupportStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ B (ω : WindingSeed K), windingPass K B ω →
    ∀ z ∈ windingCorrected K B ω, z ∈ winding K ω ∨
      ∃ C ∈ metComponents B (winding K ω), ∃ D : Set Vertex,
        isComponent 1 (project K ⁻¹' C) D ∧ z ∈ project K '' shell D

def WindingCorrectedStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ B (ω : WindingSeed K), windingPass K B ω →
    closed (windingCorrected K B ω) ∧
    (∀ i : Fin 3, homology (windingCorrected K B ω) i = if i = 0 then 1 else 0) ∧
    cells (windingCorrected K B ω) ⊆ Bᶜ

def WindingSelectionStatement : Prop :=
  ∀ K, 3 ≤ K → ∀ P : List (Cell K), closed P → homology P 0 = 1 →
    ∃ γ, selectWinding K P = some γ ∧ isRoute γ ∧ cells γ ⊆ cells P ∧ 1 ≤ homology γ 0

def WindingComponentDependenceStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ ω : WindingSeed K,
    (∀ B B', metComponents B (winding K ω) = metComponents B' (winding K ω) →
      windingRouter K B ω = windingRouter K B' ω) ∧
    (∀ B, outputCells (windingRouter K B ω) ⊆ explored B (winding K ω))

def AreaDetourTerminationStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω → ∀ b : Fin 4,
    let W := detour B (areaSegment H x ω b)
    openWalk W ∧ W.head? = (areaSegment H x ω b).head? ∧
    W.getLast? = (areaSegment H x ω b).getLast? ∧ cells W ⊆ Bᶜ

def AreaSuffixInvariantStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    ∀ b : Fin 4, ∀ k ≤ (areaSegment H x ω b).length,
    let W := areaSegment H x ω b
    ∃ i ≤ W.length, ∃ G : List Vertex, cells G ⊆ Bᶜ ∧
      (spliceStep B)^[k] W = G ++ W.drop i

def AreaRemovedArcStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    ∀ b : Fin 4, ∀ t ≤ (areaSegment H x ω b).length,
    let W := (spliceStep B)^[t] (areaSegment H x ω b)
    ∀ k ks, badIndices B W = k :: ks →
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    j + 2 - k ≤ 6*C.ncard

def arcArea (W : List Vertex) : ℝ :=
  ((W.zip (W.drop 1)).map fun e => (intCoord e.1 0 : ℝ)*
    ((intCoord e.2 1 : ℝ)-(intCoord e.1 1 : ℝ))).sum

def AreaSingleSpliceStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    ∀ b : Fin 4, ∀ t ≤ (areaSegment H x ω b).length,
    let W := (spliceStep B)^[t] (areaSegment H x ω b)
    ∀ k ks, badIndices B W = k :: ks →
    |arcArea (spliceStep B W)-arcArea W| ≤
      64 * ((component 1 B (atCell W k)).ncard : ℝ)^2

def AreaTotalCostStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    closed (areaCorrected H x B ω) ∧ cells (areaCorrected H x B ω) ⊆ Bᶜ ∧
    (areaCorrected H x B ω).length ≤ 124*(H/64) ∧
      2*(H/64:ℕ)^2 ≤ area (areaCorrected H x B ω)

def AreaCorrectedSupportStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
    (∀ z ∈ areaCorrected H x B ω, z ∈ polygon H x ω ∨
      ∃ C ∈ metComponents B (polygon H x ω), z ∈ shell C) ∧
    cells (areaCorrected H x B ω) ⊆ near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ∧
    near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ⊆ cube H x

def AreaSelectionStatement : Prop :=
  ∀ n, 256 ≤ n → ∀ P : List Vertex, closed P → P.length ≤ 124*n → 2*(n:ℝ)^2 ≤ area P →
    ∃ γ, selectArea P = some γ ∧ isRoute γ ∧ cells γ ⊆ cells P ∧
      γ.length ≤ 124*n ∧ (n:ℝ)^2/250 ≤ area γ

def AreaComponentDependenceStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    (∀ B B', metComponents B (polygon H x ω) = metComponents B' (polygon H x ω) →
      areaRouter H x B ω = areaRouter H x B' ω) ∧
    (∀ B, outputCells (areaRouter H x B ω) ⊆ explored B (polygon H x ω))

def WindingOutputAssemblyStatement : Prop :=
  WindingCorrectedStatement → WindingDetourSupportStatement → WindingSelectionStatement →
    WindingComponentDependenceStatement → ∀ K, 20 ≤ K → ∀ ω, windingOutput K ω

def AreaOutputAssemblyStatement : Prop :=
  AreaTotalCostStatement → AreaCorrectedSupportStatement → AreaSelectionStatement →
    AreaComponentDependenceStatement → ∀ H, 2^14 ≤ H → ∀ x ω, areaOutput H x ω

def WindingRejectTailStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ (ω : WindingSeed K) (ν : Measure (Cell K → Bool)) (p : ℝ),
    IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → fieldRare ν p →
    ν {B | ¬ windingPass K {z | B z = true} ω} ≤ ENNReal.ofReal (
      3*(K:ℝ)*((729*p)^(K/20)) + ∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1))

def ComponentSecondMomentStatement : Prop :=
  ∀ K (x : Cell K) (ν : Measure (Cell K → Bool)) (p : ℝ), validPeriod K →
    IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → fieldRare ν p →
    (∫⁻ B, ENNReal.ofReal (((component 1 {z | B z = true} x).ncard : ℝ)^2) ∂ν) ≤
      ENNReal.ofReal (∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1))

def AreaBudgetTailStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H) (ν : Measure (Vertex → Bool)) (p : ℝ),
    IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → fieldRare ν p →
    ν {B | ¬ budgetOK (H/64) {z | B z = true} (polygon H x ω)} ≤
      ENNReal.ofReal (20 * ∑' m : ℕ, ((m+1:ℝ)^2)*(729*p)^(m+1))

def AnchorTailStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H) (ν : Measure (Vertex → Bool)) (p : ℝ),
    IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → fieldRare ν p →
    ν {B | ¬ anchorsOK H x ω {z | B z = true}} ≤
      ENNReal.ofReal (4 * ∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1))

def SeedwiseRejectionStatement : Prop :=
  ∃ Cacc : ℝ, 0 ≤ Cacc ∧
    (∀ K, 20 ≤ K → ∀ (ω : WindingSeed K) (ν : Measure (Cell K → Bool)) (p : ℝ),
      IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → fieldRare ν p →
      ν {B | windingRouter K {z | B z = true} ω = none} ≤ ENNReal.ofReal (Cacc*p)) ∧
    (∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H) (ν : Measure (Vertex → Bool)) (p : ℝ),
      IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → fieldRare ν p →
      ν {B | areaRouter H x {z | B z = true} ω = none} ≤ ENNReal.ofReal (Cacc*p))

def RejectionAssemblyStatement : Prop :=
  WindingRejectTailStatement → AreaBudgetTailStatement → AnchorTailStatement →
    WindingSelectionStatement → AreaSelectionStatement → WindingCorrectedStatement →
    AreaTotalCostStatement → SeedwiseRejectionStatement

def AllFieldRouterMeasurableStatement : Prop :=
  letI : (K : ℕ) → MeasurableSpace (Option (List (Cell K))) := fun _ => ⊤
  routerMeasurable ∧
    (∀ K, 20 ≤ K → Measurable (fun z : (Cell K → Bool) × WindingSeed K =>
      windingRouter K {a | z.1 a = true} z.2)) ∧
    (∀ H, 2^14 ≤ H → ∀ x, Measurable (fun z : (Vertex → Bool) × AreaSeed H =>
      areaRouter H x {a | z.1 a = true} z.2))

def RouterStatement : Prop :=
  (∀ K, 20 ≤ K → ∀ ω, windingOutput K ω) ∧
    (∀ H, 2^14 ≤ H → ∀ x ω, areaOutput H x ω) ∧
    AllFieldRouterMeasurableStatement ∧ SeedwiseRejectionStatement

theorem routerAssembly (hw : WindingOutputAssemblyStatement) (ha : AreaOutputAssemblyStatement)
    (h1 : WindingCorrectedStatement) (h2 : WindingDetourSupportStatement)
    (h3 : WindingSelectionStatement) (h4 : WindingComponentDependenceStatement)
    (h5 : AreaTotalCostStatement) (h6 : AreaCorrectedSupportStatement)
    (h7 : AreaSelectionStatement) (h8 : AreaComponentDependenceStatement)
    (hm : AllFieldRouterMeasurableStatement) (hr : SeedwiseRejectionStatement) : RouterStatement :=
  ⟨hw h1 h2 h3 h4,ha h5 h6 h7 h8,hm,hr⟩

end SFLean.Full.Routes

module

public import SFLean.Full.Routes.Assemblies
public import SFLean.Statements.Surgery.Bridges
public import SFLean.Imports.Skeleton.Ch06

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def surgeryGeom (K : ℕ) : SFLean.Surgery.CellGeom (Cell K) := ⟨dist,face⟩

def cellEquiv (K : ℕ) : Cell K ≃ (Fin 3 → ZMod K) where
  toFun := Cell.coord
  invFun := Cell.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

def typedRoute {K : ℕ} (P : List (Cell K)) (h : isRoute P) : SFLean.Surgery.Route (surgeryGeom K) where
  cells := P
  nodup := h.2.1
  three_le := h.2.2.1
  adj k hk := by
    have hh := h.1 k hk
    have hlen : 0 < P.length := by omega
    simpa only [atCell,surgeryGeom,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (Nat.mod_lt _ hlen),Option.getD_some] using hh

def typedOutput {K : ℕ} : Option (List (Cell K)) → Option (SFLean.Surgery.Route (surgeryGeom K))
  | none => none
  | some P => if h : isRoute P then some (typedRoute P h) else none

def surgeryRouteMap {K : ℕ} {Ω : Type} (walk : Ω → List (Cell K))
    (router : Set (Cell K) → Ω → Option (List (Cell K))) :
    SFLean.Surgery.RouteMap (surgeryGeom K) Ω where
  route B ω := typedOutput (router B ω)
  skelCells := walk

def windingRouteMap (K : ℕ) := surgeryRouteMap (winding K) (windingRouter K)
def areaRouteMap (H : ℕ) (x : Vertex) := surgeryRouteMap (polygon H x) (areaRouter H x)

def RawStability {K : ℕ} {Ω : Type} (walk : Ω → List (Cell K))
    (router : Set (Cell K) → Ω → Option (List (Cell K))) (R Rc : ℕ) (Cch : ℝ) : Prop :=
  ∀ ω ω' (V B₀ : Finset (Cell K)), B₀ ⊆ V →
    (feasiblePairs V B₀ (fun B => router B ω) (fun B => router B ω')).card ≤
      4 ^ overlap Rc V (walk ω) (walk ω') ∧
    (overlap Rc V (walk ω) (walk ω') = 0 → ∀ B₁ B₂ γ γ', B₁ ⊆ V → B₂ ⊆ V →
      localChanges B₀ B₁ B₂ γ γ' →
      (router B₁ ω = γ ∧ router B₂ ω' = γ' ↔ router B₀ ω = γ ∧ router B₀ ω' = γ')) ∧
    (∀ B₁ B₂, B₁ ⊆ V → B₂ ⊆ V →
      (encounter R (router B₁ ω).toList.flatten (router B₂ ω').toList.flatten : ℝ) ≤
        encounter R (walk ω) (walk ω') + Cch * overlap Rc V (walk ω) (walk ω'))

def windingModel (K : ℕ) : SFLean.Skeleton.RouteModel (Cell K) where
  Skeleton := WindingSeed K
  instSkeleton := inferInstance
  Route := List (Cell K)
  instRoute := ⊤
  instOutput := ⊤
  instEnvironment := inferInstance
  instWalk := ⊤
  walk := winding K
  law := windingLaw K
  router := windingRouter K
  cells := List.toFinset
  length := List.length
  hom1 P := homology P 0
  homology P := WithLp.toLp 2 (fun i => (homology P i : ℝ))
  area _ := 0
  encounter R ω ω' := encounter R (winding K ω) (winding K ω')
  componentEncounter Rc ω ω' := softContact Rc (winding K ω) (winding K ω')
  overlap Rc V ω ω' := overlap Rc V (winding K ω) (winding K ω')
  pairStability := RawStability (winding K) (windingRouter K)
  geometric scale := scale = K ∧ (∀ ω, closed (winding K ω) ∧ 0 < (winding K ω).length) ∧
    (∀ B ω γ, windingRouter K B ω = some γ → isRoute γ)
  componentLocal := ∀ ω, componentLocal (winding K ω) (fun B => windingRouter K B ω)

def areaModel (H : ℕ) (x : Vertex) : SFLean.Skeleton.RouteModel Vertex where
  Skeleton := AreaSeed H
  instSkeleton := inferInstance
  Route := List Vertex
  instRoute := ⊤
  instOutput := ⊤
  instEnvironment := inferInstance
  instWalk := ⊤
  walk := polygon H x
  law := areaLaw H
  router := areaRouter H x
  cells := List.toFinset
  length := List.length
  hom1 _ := 0
  homology _ := 0
  area := area
  encounter R ω ω' := encounter R (polygon H x ω) (polygon H x ω')
  componentEncounter Rc ω ω' := softContact Rc (polygon H x ω) (polygon H x ω')
  overlap Rc V ω ω' := overlap Rc V (polygon H x ω) (polygon H x ω')
  pairStability := RawStability (polygon H x) (areaRouter H x)
  geometric scale := scale = H ∧ (∀ ω, closed (polygon H x ω) ∧ 0 < (polygon H x ω).length) ∧
    (∀ B ω γ, areaRouter H x B ω = some γ → isRoute γ)
  componentLocal := ∀ ω, componentLocal (polygon H x ω) (fun B => areaRouter H x B ω)

def MetricDictionaryStatement : Prop :=
  (∀ x y : Vertex,
    dist x y = SFLean.Surgery.intCellGeom.dist (cellEquiv 0 x) (cellEquiv 0 y) ∧
    (face x y ↔ SFLean.Surgery.intCellGeom.face (cellEquiv 0 x) (cellEquiv 0 y))) ∧
  (∀ K, 3 ≤ K → ∀ x y : Cell K,
    dist x y = (SFLean.Surgery.torusCellGeom K).dist (cellEquiv K x) (cellEquiv K y) ∧
    (face x y ↔ (SFLean.Surgery.torusCellGeom K).face (cellEquiv K x) (cellEquiv K y)))

def TypedOutputDictionaryStatement : Prop :=
  ∀ K (γ : Option (List (Cell K))), (∀ P, γ = some P → isRoute P) →
    ((typedOutput γ).toList.flatMap SFLean.Surgery.Route.cells) = γ.toList.flatten

theorem typedOutputDictionary : TypedOutputDictionaryStatement := by
  intro K γ h
  cases γ with
  | none => rfl
  | some P => simp [typedOutput,h P rfl,typedRoute]

theorem encounterDictionary (K R : ℕ) (P Q : List (Cell K)) :
    SFLean.Surgery.encounter (surgeryGeom K) R P Q = encounter R P Q := by
  simp only [SFLean.Surgery.encounter,encounter,surgeryGeom,List.length_flatMap]
  rfl

def AstarDictionaryStatement : Prop :=
  ∀ K (Ω : Type) (walk : Ω → List (Cell K)) router Rc V ω ω', validPeriod K → 1 ≤ Rc →
    SFLean.Surgery.Astar (surgeryRouteMap walk router) Rc V ω ω' = overlap Rc V (walk ω) (walk ω')

def H5cRealizationStatement : Prop :=
  StabilityStatement → AstarDictionaryStatement →
    ∀ K (Ω : Type) (walk : Ω → List (Cell K)) router R Rc,
    validPeriod K → R+2 ≤ Rc →
    (∀ ω, closed (walk ω) ∧ 0 < (walk ω).length ∧
      componentLocal (walk ω) (fun B => router B ω)) →
    ∀ ω ω' (V B₀ : Finset (Cell K)), B₀ ⊆ V →
    SFLean.Surgery.H5c (surgeryRouteMap walk router) R Rc (54*(2*(R:ℝ)+1)^3) ω ω' V B₀

def L1RealizationStatement : Prop :=
  RouterStatement → NominalGeometryStatement → SeedLawsStatement → StatisticsMeasurableStatement →
    StabilityStatement → ∀ R Rc, R+2 ≤ Rc →
    (∀ K, 20 ≤ K → SFLean.Skeleton.SkeletonMeasurable (windingModel K) R Rc ∧
      SFLean.Skeleton.RouterMeasurable (windingModel K) ∧ (windingModel K).geometric K ∧
      (windingModel K).componentLocal ∧ (windingModel K).pairStability R Rc (54*(2*(R:ℝ)+1)^3)) ∧
    (∀ H, 2^14 ≤ H → ∀ x, SFLean.Skeleton.SkeletonMeasurable (areaModel H x) R Rc ∧
      SFLean.Skeleton.RouterMeasurable (areaModel H x) ∧ (areaModel H x).geometric H ∧
      (areaModel H x).componentLocal ∧ (areaModel H x).pairStability R Rc (54*(2*(R:ℝ)+1)^3))

def FiniteFieldRarityStatement : Prop :=
  ∀ K (ν : Measure (Finset (Cell K))) (p : ℝ), IsProbabilityMeasure ν → 0 ≤ p → rare ν p →
    let f := fun V : Finset (Cell K) => fun x : Cell K => decide (x ∈ V)
    IsProbabilityMeasure (ν.map f) ∧ fieldRare (ν.map f) p

def FiniteRejectionStatement : Prop :=
  ∃ Cacc : ℝ, 0 ≤ Cacc ∧
    (∀ K, 20 ≤ K → ∀ (ν : Measure (Finset (Cell K))) (p : ℝ),
      IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → rare ν p →
      (∫⁻ B, (windingLaw K) {ω | windingRouter K B ω = none} ∂ν) ≤ ENNReal.ofReal (Cacc*p)) ∧
    (∀ H, 2^14 ≤ H → ∀ x (ν : Measure (Finset Vertex)) (p : ℝ),
      IsProbabilityMeasure ν → 0 ≤ p → p ≤ 1/1458 → rare ν p →
      (∫⁻ B, (areaLaw H) {ω | areaRouter H x B ω = none} ∂ν) ≤ ENNReal.ofReal (Cacc*p))

def RejectionFubiniStatement : Prop :=
  SeedLawsStatement → AllFieldRouterMeasurableStatement →
    FiniteFieldRarityStatement → SeedwiseRejectionStatement → FiniteRejectionStatement

def routeConstants (R Rc : ℕ) (κ ξ C Cacc : ℝ) (penv : ℝ → ℝ) : SFLean.Skeleton.RouteConstants where
  K0 := 2^14
  R := R
  Rc := Rc
  κ := κ
  ξ := ξ
  p0 := 1/1458
  Cacc := Cacc
  Cch := 54*(2*(R:ℝ)+1)^3
  Ch := C
  Cs := C
  Cfin _ := C
  penv := penv

def H5PackageStatement : Prop :=
  ∀ R Rc, 123 ≤ R → R+2 ≤ Rc → ∃ κ ξ C Cacc : ℝ, ∃ penv : ℝ → ℝ,
    0 < κ ∧ 0 < ξ ∧ 0 ≤ C ∧ 0 ≤ Cacc ∧ (∀ c ≥ 0, 0 < penv c) ∧
    (∀ K (hK : 20 ≤ K),
      letI : NeZero K := ⟨by omega⟩
      SFLean.Skeleton.H5 (windingModel K) (allTorus K) K (routeConstants R Rc κ ξ C Cacc penv)) ∧
    (∀ H, 2^14 ≤ H → ∀ x, SFLean.Skeleton.H5 (areaModel H x) (cubeCells H x) H
      (routeConstants R Rc κ ξ C Cacc penv))

def H5AssemblyStatement : Prop :=
  L1RealizationStatement → RouterStatement → NominalGeometryStatement → SeedLawsStatement →
    StatisticsMeasurableStatement → StabilityStatement → NominalMomentsStatement →
    FiniteRejectionStatement → FinalRoutesStatement → ZetaWindowStatement → H5PackageStatement

theorem h5d_of_iterated {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (μ : Measure B) [SFinite μ] (f : A × B → ℝ) (hf : Measurable f)
    (b : ℝ) (h : (∫⁻ a, ∫⁻ z, ENNReal.ofReal (Real.exp (f (a,z))) ∂μ ∂ν) ≤
      ENNReal.ofReal (1+b)) : SFLean.Surgery.H5dInstanceStatement (ν.prod μ) f 1 b := by
  unfold SFLean.Surgery.H5dInstanceStatement
  simp only [one_mul]
  calc
    _ = ∫⁻ a, ∫⁻ z, ENNReal.ofReal (Real.exp (f (a,z))) ∂μ ∂ν :=
      lintegral_prod _ (by fun_prop)
    _ ≤ _ := h

end SFLean.Full.Routes

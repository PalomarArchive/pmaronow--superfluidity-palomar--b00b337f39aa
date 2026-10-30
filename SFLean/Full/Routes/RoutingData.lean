module

public import SFLean.Full.Routes.Skeletons

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def nnReach (B : Set Vertex) (x y : Vertex) : Prop :=
  x ∈ B ∧ y ∈ B ∧ Relation.ReflTransGen
    (fun a b => a ∈ B ∧ b ∈ B ∧ face a b) x y

def exterior (C : Set Vertex) : Set Vertex :=
  {x | x ∉ C ∧ Set.Infinite {y | nnReach Cᶜ x y}}

def fill (C : Set Vertex) : Set Vertex := (exterior C)ᶜ

def shell (C : Set Vertex) : Set Vertex :=
  {x | x ∈ exterior C ∧ ∃ y ∈ C, dist x y = 1}

def coordinateBox (C : Set Vertex) : Set Vertex :=
  {x | ∀ i, (∃ y ∈ C, intCoord y i ≤ intCoord x i) ∧
    (∃ y ∈ C, intCoord x i ≤ intCoord y i)}

def pathIn (C : Set Vertex) (a b : Vertex) (W : List Vertex) : Prop :=
  openWalk W ∧ W.head? = some a ∧ W.getLast? = some b ∧ cells W ⊆ C

/-- The shortest path, with the lexicographically first vertex sequence used for ties. -/
def shellPath (C : Set Vertex) (a b : Vertex) : List Vertex :=
  Classical.epsilon fun W => pathIn (shell C) a b W ∧
    ∀ W', pathIn (shell C) a b W' → W.length ≤ W'.length ∧
      (W.length = W'.length → ¬ List.Lex cellLT W' W)

def badIndices (B : Set Vertex) (W : List Vertex) : List ℕ :=
  (List.range W.length).filter fun k => atCell W k ∈ B

def spliceStep (B : Set Vertex) (W : List Vertex) : List Vertex :=
  match badIndices B W with
  | [] => W
  | k :: _ =>
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    W.take (k-1) ++ shellPath C (atCell W (k-1)) (atCell W (j+1)) ++ W.drop (j+2)

def detour (B : Set Vertex) (W : List Vertex) : List Vertex :=
  (spliceStep B)^[W.length] W

def windingSizeOK (K : ℕ) (B : Set (Cell K)) (P : List (Cell K)) : Prop :=
  ∀ C ∈ metComponents B P, C.Finite ∧ C.ncard < K/20

def windingFillOK (K : ℕ) (B : Set (Cell K)) (P : List (Cell K)) (a : Vertex) : Prop :=
  ∀ C ∈ metComponents B P, ∀ D : Set Vertex,
    isComponent 1 (project K ⁻¹' C) D → project K a ∉ project K '' fill D

def budgetOK (n : ℕ) (B : Set Vertex) (P : List Vertex) : Prop :=
  (∀ C ∈ metComponents B P, C.Finite) ∧
    ∑ C ∈ metComponents B P, C.ncard^2 ≤ n

def anchorsOK (H : ℕ) (x : Vertex) (ω : AreaSeed H) (B : Set Vertex) : Prop :=
  ∀ C ∈ metComponents B (polygon H x ω), ∀ b : Fin 4, anchor H x ω b ∉ fill C

def selectWinding (K : ℕ) (W : List (Cell K)) : Option (List (Cell K)) :=
  ((cycles W).find? fun c => 0 < homology c 0).map canonical

def selectArea (W : List Vertex) : Option (List Vertex) :=
  let cs := cycles W
  if ∃ c ∈ cs, 0 < area c then
    (cs.find? fun c => ∀ d ∈ cs, area d ≤ area c).map canonical
  else none

def windingCorrected (K : ℕ) (B : Set (Cell K)) (ω : WindingSeed K) : List (Cell K) :=
  ((detour (project K ⁻¹' B) (windingLift K ω)).dropLast).map (project K)

def areaCorrected (H : ℕ) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H) : List Vertex :=
  (List.finRange 4).flatMap fun b => (detour B (areaSegment H x ω b)).dropLast

def windingRouter (K : ℕ) (B : Set (Cell K)) (ω : WindingSeed K) : Option (List (Cell K)) :=
  if windingSizeOK K B (winding K ω) ∧
      windingFillOK K B (winding K ω) (windingBase K ω 0) then
    selectWinding K (windingCorrected K B ω) else none

def areaRouter (H : ℕ) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H) : Option (List Vertex) :=
  if budgetOK (H/64) B (polygon H x ω) ∧ anchorsOK H x ω B then
    selectArea (areaCorrected H x B ω) else none

def windingOutput (K : ℕ) (ω : WindingSeed K) : Prop :=
  componentLocal (winding K ω) (fun B => windingRouter K B ω) ∧
  ∀ B γ, windingRouter K B ω = some γ → cells γ ⊆ Bᶜ ∧
    1 ≤ homology γ 0 ∧
    ∀ z ∈ γ, z ∈ winding K ω ∨ ∃ C ∈ metComponents B (winding K ω),
      ∃ D : Set Vertex, isComponent 1 (project K ⁻¹' C) D ∧ z ∈ project K '' shell D

def areaOutput (H : ℕ) (x : Vertex) (ω : AreaSeed H) : Prop :=
  componentLocal (polygon H x ω) (fun B => areaRouter H x B ω) ∧
  ∀ B γ, areaRouter H x B ω = some γ → cells γ ⊆ Bᶜ ∧
    γ.length ≤ 124*(H/64) ∧ (H/64:ℕ)^2/(250:ℝ) ≤ area γ ∧
    (∀ z ∈ γ, z ∈ polygon H x ω ∨ ∃ C ∈ metComponents B (polygon H x ω), z ∈ shell C) ∧
    cells γ ⊆ near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ∧
    near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ⊆ cube H x

def routerMeasurable : Prop :=
  letI : (K : ℕ) → MeasurableSpace (Option (List (Cell K))) := fun _ => ⊤
  (∀ K, 20 ≤ K →
    (∀ B : Set (Cell K), Measurable (windingRouter K B)) ∧
    Measurable (fun z : Finset (Cell K) × WindingSeed K => windingRouter K z.1 z.2)) ∧
  (∀ H, 2^14 ≤ H → ∀ x : Vertex,
    (∀ B : Set Vertex, Measurable (areaRouter H x B)) ∧
    Measurable (fun z : Finset Vertex × AreaSeed H => areaRouter H x z.1 z.2))

end SFLean.Full.Routes

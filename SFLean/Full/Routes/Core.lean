module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Countable.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

/-- Period zero denotes the integer lattice; positive periods denote the torus. -/
structure Cell (K : ℕ) where
  coord : Fin 3 → ZMod K
  deriving DecidableEq, Inhabited

instance cellCountable (K : ℕ) : Countable (Cell K) := by
  letI : Countable (ZMod K) := by
    cases K with
    | zero => exact inferInstanceAs (Countable ℤ)
    | succ k => infer_instance
  exact (show Function.Injective (Cell.coord (K := K)) from by
    rintro ⟨x⟩ ⟨y⟩ h
    cases h
    rfl).countable

instance cellMeasurable (K : ℕ) : MeasurableSpace (Cell K) := ⊤

instance cellSingletons (K : ℕ) : MeasurableSingletonClass (Cell K) :=
  ⟨fun _ => trivial⟩

abbrev Vertex := Cell 0

def intCoord (x : Vertex) (i : Fin 3) : ℤ := x.coord i
def ofInt (x : Fin 3 → ℤ) : Vertex := ⟨x⟩

def validPeriod (K : ℕ) : Prop := K = 0 ∨ 3 ≤ K

def project (K : ℕ) (x : Vertex) : Cell K := ⟨fun i => (intCoord x i : ZMod K)⟩

def representative : {K : ℕ} → Cell K → Fin 3 → ℤ
  | 0, x, i => x.coord i
  | _ + 1, x, i => (x.coord i).val

def coordDist : {K : ℕ} → Cell K → Cell K → Fin 3 → ℕ
  | 0, x, y, i => (x.coord i - y.coord i).natAbs
  | k + 1, x, y, i =>
      min (Nat.dist (x.coord i).val (y.coord i).val)
        (k + 1 - Nat.dist (x.coord i).val (y.coord i).val)

def dist {K : ℕ} (x y : Cell K) : ℕ := Finset.univ.sup (coordDist x y)

def face {K : ℕ} (x y : Cell K) : Prop :=
  ∃ i : Fin 3, coordDist x y i = 1 ∧ ∀ j, j ≠ i → x.coord j = y.coord j

def rangeAdj {K : ℕ} (r : ℕ) (x y : Cell K) : Prop := x ≠ y ∧ dist x y ≤ r

def reaches {K : ℕ} (r : ℕ) (B : Set (Cell K)) (x y : Cell K) : Prop :=
  x ∈ B ∧ y ∈ B ∧
    Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x y

def component {K : ℕ} (r : ℕ) (B : Set (Cell K)) (x : Cell K) : Set (Cell K) :=
  {y | reaches r B x y}

def connected {K : ℕ} (r : ℕ) (B : Set (Cell K)) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, reaches r B x y

def isComponent {K : ℕ} (r : ℕ) (B C : Set (Cell K)) : Prop :=
  ∃ x ∈ B, C = component r B x

def near {K : ℕ} (r : ℕ) (B : Set (Cell K)) : Set (Cell K) :=
  {x | ∃ y ∈ B, dist x y ≤ r}

def cells {K : ℕ} (P : List (Cell K)) : Set (Cell K) := {x | x ∈ P}

def atCell {K : ℕ} (P : List (Cell K)) (i : ℕ) : Cell K := P[i]?.getD default

/-- A closed walk is stored as its occurrence list, without the closing repeat. -/
def closed {K : ℕ} (P : List (Cell K)) : Prop :=
  ∀ i < P.length, face (atCell P i) (atCell P ((i + 1) % P.length))

def openWalk (P : List Vertex) : Prop :=
  ∀ i, i + 1 < P.length → face (atCell P i) (atCell P (i + 1))

def edges {K : ℕ} (P : List (Cell K)) : List (Cell K × Cell K) :=
  P.zip (P.drop 1 ++ P.take 1)

def cellLT {K : ℕ} (x y : Cell K) : Prop :=
  ∃ i : Fin 3, (∀ j, j < i → representative x j = representative y j) ∧
    representative x i < representative y i

def canonical {K : ℕ} (P : List (Cell K)) : List (Cell K) :=
  P.rotate ((List.range P.length).foldl
    (fun i j => if cellLT (atCell P j) (atCell P i) then j else i) 0)

def isRoute {K : ℕ} (P : List (Cell K)) : Prop :=
  closed P ∧ P.Nodup ∧ 3 ≤ P.length ∧ canonical P = P

def outputCells {K : ℕ} (γ : Option (List (Cell K))) : Set (Cell K) :=
  cells (γ.toList.flatten)

def encounter {K : ℕ} (R : ℕ) (P Q : List (Cell K)) : ℕ :=
  (P.map fun x => (Q.filter fun y => dist x y ≤ R).length).sum

/-- The empty opposing occurrence list has zero soft contact, including for rejection. -/
def softContact {K : ℕ} (Rc : ℕ) (P Q : List (Cell K)) : ℝ :=
  if Q = [] then 0 else
    (P.map fun x => Real.exp (-((Q.map (dist x)).foldl min
      (dist x (atCell Q 0)) : ℝ) / Rc)).sum

def area (P : List Vertex) : ℝ :=
  ((edges P).map fun e => (intCoord e.1 0 : ℝ) *
    ((intCoord e.2 1 : ℝ) - (intCoord e.1 1 : ℝ))).sum

def stepDelta {K : ℕ} (x y : Cell K) : Vertex :=
  if K = 0 then ⟨fun i => representative y i - representative x i⟩ else
    ⟨fun i => if y.coord i = x.coord i + 1 then 1 else
      if x.coord i = y.coord i + 1 then -1 else 0⟩

def homology {K : ℕ} (P : List (Cell K)) (i : Fin 3) : ℤ :=
  if K = 0 then 0 else
    ((edges P).map fun e => intCoord (stepDelta e.1 e.2) i).sum / (K : ℤ)

def repeats {K : ℕ} (W : List (Cell K)) : List (ℕ × ℕ) :=
  (List.range W.length).flatMap fun j =>
    ((List.range j).filter fun i => atCell W i = atCell W j).map fun i => (i,j)

def cyclesAux {K : ℕ} : ℕ → List (Cell K) → List (List (Cell K))
  | 0, _ => []
  | n + 1, W => match repeats W with
    | [] => []
    | (i,j) :: _ => (W.drop i).take (j-i) ::
        cyclesAux n (W.take (i+1) ++ W.drop (j+1))

def cycles {K : ℕ} (P : List (Cell K)) : List (List (Cell K)) :=
  cyclesAux P.length (P ++ P.take 1)

def metComponents {K : ℕ} (B : Set (Cell K)) (P : List (Cell K)) : Finset (Set (Cell K)) :=
  ((P.filter fun x => x ∈ B).map (component 1 B)).toFinset

def explored {K : ℕ} (B : Set (Cell K)) (P : List (Cell K)) : Set (Cell K) :=
  cells P ∪ near 1 (⋃ C ∈ metComponents B P, C)

def componentLocal {K : ℕ} (P : List (Cell K))
    (r : Set (Cell K) → Option (List (Cell K))) : Prop :=
  (∀ B γ, r B = some γ → isRoute γ) ∧
  (∀ B B', metComponents B P = metComponents B' P → r B = r B') ∧
  (∀ B, outputCells (r B) ⊆ explored B P)

def shared {K : ℕ} (Rc : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) : Finset (Cell K) :=
  V.filter fun x =>
    (∃ y ∈ component Rc (V : Set (Cell K)) x, y ∈ near Rc (cells P)) ∧
    (∃ y ∈ component Rc (V : Set (Cell K)) x, y ∈ near Rc (cells Q))

def overlap {K : ℕ} (Rc : ℕ) (V : Finset (Cell K)) (P Q : List (Cell K)) : ℕ :=
  (shared Rc V P Q).card

def synthetic {K : ℕ} (Rc : ℕ) (V B₀ D : Finset (Cell K))
    (P Q : List (Cell K)) : Finset (Cell K) := (B₀ \ shared Rc V P Q) ∪ D

def routeList {K : ℕ} (Rc : ℕ) (V B₀ : Finset (Cell K)) (P Q : List (Cell K))
    (r : Set (Cell K) → Option (List (Cell K))) : Finset (Option (List (Cell K))) :=
  (shared Rc V P Q).powerset.image fun D => r (synthetic Rc V B₀ D P Q)

def rare {K : ℕ} (ν : Measure (Finset (Cell K))) (p : ℝ) : Prop :=
  ∀ F : Finset (Cell K), ν {V | F ⊆ V} ≤ ENNReal.ofReal (p ^ F.card)

def fieldRare {K : ℕ} (ν : Measure (Cell K → Bool)) (p : ℝ) : Prop :=
  ∀ F : Finset (Cell K), ν {B | ∀ x ∈ F, B x = true} ≤ ENNReal.ofReal (p ^ F.card)

def qvalue (Rc : ℕ) (p c : ℝ) : ℝ := (2 * (Rc : ℝ) + 1)^6 * p * Real.exp c

def zeta (Rc : ℕ) (p c : ℝ) : ℝ :=
  Real.exp 1 * (2 * (Rc : ℝ) + 1)^3 * Real.sqrt (qvalue Rc p c) /
    (1 - Real.sqrt (qvalue Rc p c))

theorem charge_nonneg (R : ℕ) : 0 ≤ 54 * (2 * (R : ℝ) + 1)^3 := by positivity

end SFLean.Full.Routes

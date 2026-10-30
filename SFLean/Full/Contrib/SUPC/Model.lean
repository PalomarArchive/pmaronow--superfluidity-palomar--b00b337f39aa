module

public import SFLean.Full.Contrib.SUPT.Close
public import SFLean.Full.Contrib.BHYP.FeynmanKac

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths SUPT

structure Job where
  shape : Set R3
  K : ℕ+
  N : ℕ
  alpha : ℝ
  T : Operators.Temperature
  t : Duration

def length (q : Job) : Length := integerLength q.K.val q.K.property
def region (q : Job) : Set R3 := dilatedContainer q.shape (length q)
def native (q : Job) : SFLean.Full.Thermal.Slab.Parameters :=
  ⟨.container (region q), q.N, q.alpha, q.T.val, q.t.val⟩
def density (q : Job) : ℝ := SFLean.Full.Thermal.Slab.density (native q)
def params (s : SpatialData) (q : Job) (H : ℝ) : Thermal.Parameters :=
  localParameters s H (density q) q.alpha q.t.val

def ShapeRange (q : Job) : Prop :=
  IsOpen q.shape ∧ q.shape.Nonempty ∧ Bornology.IsBounded q.shape ∧
    shapeScale q.shape ≤ (q.K.val : ℝ)

def InRange (s : SpatialData) (D0 : ℝ) (q : Job) : Prop :=
  ShapeRange q ∧ 0 < q.N ∧ s.alpha0/2 ≤ q.alpha ∧ q.alpha ≤ 2*s.alpha0 ∧
  q.T.val ≤ (s.alpha0/16)/Real.log (density q) ∧ D0 ≤ density q ∧
  2*q.t.val < q.T.val⁻¹ ∧ q.t.val ≤ 1

theorem inRange_mono (s : SpatialData) {D D' : ℝ} (h : D ≤ D')
    (q : Job) (hq : InRange s D' q) : InRange s D q :=
  ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
    h.trans hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩

def slab (q : Job) : Measure (ContainerPath q.N) :=
  if h : 2*q.t.val < q.T.val⁻¹ then
    containerSlab q.N (length q) (q.alpha/density q) q.shape (betaOf q.T) q.t h else 0

def equilibrium (q : Job) : Measure (Start q.N) :=
  (Paths.containerBose q.N (length q) (q.alpha/density q) q.shape (betaOf q.T)).map
    (fun x => x.2 zeroTime)

def sites (q : Job) (A : Finset (Fin 3 → ℤ)) : Prop :=
  ∀ v ∈ A, interior q.shape (length q) v

def low (s : SpatialData) (q : Job) (v : Fin 3 → ℤ) (X : Start q.N) : Prop :=
  ((containerStarts v X).card : ℝ) < s.ell*density q

def close (s : SpatialData) (q : Job) (v : Fin 3 → ℤ) (X : Start q.N) : Prop :=
  s.theta*density q ≤ ((containerClose (Thermal.closeScale (params s q 0)) v X).card : ℝ)

def bad (s : SpatialData) (q : Job) (H : ℝ) (j : Fin 6)
    (v : Fin 3 → ℤ) (x : ContainerPath q.N) : Prop :=
  match j.val with
  | 0 => low s q v (x zeroTime)
  | 1 => close s q v (x zeroTime)
  | 2 => close s q v (x oneTime)
  | 3 => H*density q < ((containerVisitors v x).card : ℝ)
  | 4 => ¬∀ i, containerVisits v x i →
      Thermal.regularLift (params s q H) (containerParticlePath q.N x i)
  | _ => s.theta*density q ≤ ((containerLongVisitors v x).card : ℝ)

def pathEvent (s : SpatialData) (q : Job) (E : SFLean.Full.Thermal.Slab.Event)
    (z : C(Time, R3)) : Prop :=
  match E with
  | .all => True
  | .diameter => 1 < Thermal.euclideanDiameter zeroTime oneTime z
  | .irregular => ¬Thermal.regularLift (params s q 0) z

def markedCount (s : SpatialData) (q : Job) (E : SFLean.Full.Thermal.Slab.Event)
    (v : Fin 3 → ℤ) (x : ContainerPath q.N) : ℕ :=
  (Finset.univ.filter fun i => containerVisits v x i ∧
    pathEvent s q E (containerParticlePath q.N x i)).card

def statistic (s : SpatialData) (q : Job) (E : SFLean.Full.Thermal.Slab.Event)
    (A : Finset (Fin 3 → ℤ)) (x : ContainerPath q.N) : ℝ :=
  ∑ v ∈ A, (markedCount s q E v x : ℝ)

def SpatialRates (s : SpatialData) : Prop :=
  ∃ c D0 : ℝ, 0 < c ∧ 2 < D0 ∧ ∀ q, InRange s D0 q →
    ∀ A : Finset (Fin 3 → ℤ), sites q A →
    equilibrium q {X | ∀ v ∈ A, low s q v X} ≤
      ENNReal.ofReal (Real.exp (-c*density q*A.card)) ∧
    equilibrium q {X | ∀ v ∈ A, close s q v X} ≤
      ENNReal.ofReal (Real.exp (-c*s.theta*s.b*density q^(2/3:ℝ)*A.card))

def RateBudget (z : SpatialBudget) : Prop :=
  BudgetValid z ∧ ∀ s, BaseSpatial s → Compatible z s → SpatialRates s

def selectedBudget : SpatialBudget :=
  if h : ∃ z, RateBudget z then Classical.choose h else ⟨2, 1, 1, 1⟩

def GoodSpatialC (s : SpatialData) : Prop :=
  GoodSpatial s ∧ Compatible selectedBudget s

theorem selectedBudget_valid : BudgetValid selectedBudget := by
  unfold selectedBudget
  split
  · exact (Classical.choose_spec ‹∃ z, RateBudget z›).1
  · norm_num [BudgetValid]

theorem selectedBudget_rates (h : ∃ z, RateBudget z) : RateBudget selectedBudget := by
  simp only [selectedBudget, dite_eq_left h]
  exact Classical.choose_spec h

end SFLean.Full.Contrib.SUPC

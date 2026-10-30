module

public import SFLean.Full.Contrib.SUPT.Foundations
public import SFLean.Full.Fix2.THM2.Supply
public import SFLean.Full.Thermal.Slab.Counting

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness
open Paths

structure Job where
  K : ℕ+
  N : ℕ
  alpha : ℝ
  T : Operators.Temperature
  t : Duration

def length (q : Job) : Length := integerLength q.K.val q.K.property
def density (q : Job) : ℝ := (q.N : ℝ)/(q.K.val : ℝ)^3
def native (q : Job) : SFLean.Full.Thermal.Slab.Parameters :=
  ⟨.torus (length q), q.N, q.alpha, q.T.val, q.t.val⟩
def spatial (s : SpatialData) : SFLean.Full.Thermal.Slab.Spatial :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩
def params (s : SpatialData) (q : Job) (H : ℝ) : Thermal.Parameters :=
  localParameters s H (density q) q.alpha q.t.val

/-- Every density floor precedes the volume, temperature, and tested set. -/
def InRange (s : SpatialData) (D0 : ℝ) (q : Job) : Prop :=
  100 ≤ q.K.val ∧ 0 < q.N ∧ s.alpha0/2 ≤ q.alpha ∧ q.alpha ≤ 2*s.alpha0 ∧
  q.T.val ≤ (s.alpha0/16)/Real.log (density q) ∧ D0 ≤ density q ∧
  2*q.t.val < q.T.val⁻¹ ∧ q.t.val ≤ 1

theorem inRange_mono (s : SpatialData) {D D' : ℝ} (h : D ≤ D')
    (q : Job) (hq : InRange s D' q) : InRange s D q :=
  ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
    h.trans hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩

theorem density_pos (q : Job) (hN : 0 < q.N) : 0 < density q := by
  exact div_pos (by exact_mod_cast hN) (pow_pos (by exact_mod_cast q.K.property) 3)

def slab (q : Job) : Measure (ConfigurationPath q.N (length q)) :=
  if h : 2*q.t.val < q.T.val⁻¹ then
    torusSlab q.N (length q) (q.alpha/density q) (betaOf q.T) q.t h else 0

def equilibrium (q : Job) : Measure (Configuration q.N (length q)) :=
  (Paths.bose q.N (length q) (q.alpha/density q) (betaOf q.T)).map
    (fun x => x.2 zeroTime)

def low (s : SpatialData) (q : Job) (v : Fin 3 → Fin q.K.val)
    (X : Configuration q.N (length q)) : Prop :=
  ((Thermal.starts (length q) (Thermal.cellCenter (length q) v) X).card : ℝ) <
    s.ell*density q

def close (s : SpatialData) (q : Job) (v : Fin 3 → Fin q.K.val)
    (X : Configuration q.N (length q)) : Prop :=
  s.theta*density q ≤ ((Thermal.closeLabels (length q)
    (Thermal.closeScale (params s q 0)) (Thermal.cellCenter (length q) v) X).card : ℝ)

def bad (s : SpatialData) (q : Job) (H : ℝ) (j : Fin 6)
    (v : Fin 3 → Fin q.K.val) (x : ConfigurationPath q.N (length q)) : Prop :=
  match j.val with
  | 0 => low s q v (x zeroTime)
  | 1 => close s q v (x zeroTime)
  | 2 => close s q v (x oneTime)
  | 3 => H*density q < ((Thermal.visitors (length q)
      (Thermal.cellCenter (length q) v) x).card : ℝ)
  | 4 => ¬∀ i, Thermal.visits (length q) (Thermal.cellCenter (length q) v) i x →
      Thermal.regular (length q) (params s q H) (particlePath q.N (length q) x i)
  | _ => s.theta*density q ≤ ((Thermal.longVisitors (length q)
      (Thermal.cellCenter (length q) v) x).card : ℝ)

def pathEvent (s : SpatialData) (q : Job) (E : SFLean.Full.Thermal.Slab.Event)
    (z : C(Time, Torus (length q))) : Prop :=
  match E with
  | .all => True
  | .diameter => 1 < Thermal.liftedDiameter (length q) zeroTime oneTime z
  | .irregular => ¬Thermal.regular (length q) (params s q 0) z

def markedCount (s : SpatialData) (q : Job) (E : SFLean.Full.Thermal.Slab.Event)
    (v : Fin 3 → Fin q.K.val) (x : ConfigurationPath q.N (length q)) : ℕ :=
  (Finset.univ.filter fun i => Thermal.visits (length q)
    (Thermal.cellCenter (length q) v) i x ∧
    pathEvent s q E (particlePath q.N (length q) x i)).card

def statistic (s : SpatialData) (q : Job) (E : SFLean.Full.Thermal.Slab.Event)
    (A : Finset (Fin 3 → Fin q.K.val)) (x : ConfigurationPath q.N (length q)) : ℝ :=
  ∑ v ∈ A, (markedCount s q E v x : ℝ)

def BaseSpatial (s : SpatialData) : Prop :=
  NumericalLocalConditions s ∧ SFLean.Full.Thermal.Slab.regularityBudget (spatial s) ∧
    0 < s.Creg

/-- Purely numerical thresholds, with no proof-valued data. -/
structure SpatialBudget where
  alphaMin : ℝ
  ellMax : ℝ
  bMax : ℝ
  closeCost : ℝ

def BudgetValid (z : SpatialBudget) : Prop :=
  2 ≤ z.alphaMin ∧ 0 < z.ellMax ∧ 0 < z.bMax ∧ 0 < z.closeCost

def Compatible (z : SpatialBudget) (s : SpatialData) : Prop :=
  z.alphaMin ≤ s.alpha0 ∧ s.ell ≤ z.ellMax ∧ s.b ≤ z.bMax ∧
    z.closeCost*s.b^3 ≤ s.theta

/-- The two spatial large-deviation estimates, on the physical equilibrium law. -/
def SpatialRates (s : SpatialData) : Prop :=
  ∃ c D0 : ℝ, 0 < c ∧ 2 < D0 ∧ ∀ q, InRange s D0 q →
    ∀ A : Finset (Fin 3 → Fin q.K.val),
    equilibrium q {X | ∀ v ∈ A, low s q v X} ≤
      ENNReal.ofReal (Real.exp (-c*density q*A.card)) ∧
    equilibrium q {X | ∀ v ∈ A, close s q v X} ≤
      ENNReal.ofReal (Real.exp (-c*s.theta*s.b*density q^(2/3:ℝ)*A.card))

def RateBudget (z : SpatialBudget) : Prop :=
  BudgetValid z ∧ ∀ s, BaseSpatial s → Compatible z s → SpatialRates s

/-- Total selection: the fallback is used only if spatial calibration is unavailable. -/
def selectedBudget : SpatialBudget :=
  if h : ∃ z, RateBudget z then Classical.choose h else ⟨2, 1, 1, 1⟩

def GoodSpatial (s : SpatialData) : Prop :=
  BaseSpatial s ∧ Compatible selectedBudget s

theorem selectedBudget_valid : BudgetValid selectedBudget := by
  unfold selectedBudget
  split
  · exact (Classical.choose_spec ‹∃ z, RateBudget z›).1
  · norm_num [BudgetValid]

theorem selectedBudget_rates (h : ∃ z, RateBudget z) : RateBudget selectedBudget := by
  simp only [selectedBudget, dite_eq_left h]
  exact Classical.choose_spec h

end SFLean.Full.Contrib.SUPT

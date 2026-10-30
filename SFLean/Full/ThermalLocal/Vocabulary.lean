module

public import SFLean.Full.Defs.Paths.Observables
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Literal local tests, P:3271–3346. Physical time is rescaled to [0,1]. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

structure Parameters where
  D : ℝ
  α : ℝ
  t : ℝ
  b : ℝ
  Creg : ℝ
  ell : ℝ
  theta : ℝ
  H : ℝ

def radius (p : Parameters) : ℝ := p.α / p.D
def closeScale (p : Parameters) : ℝ := p.b * p.D ^ (-(1/3) : ℝ)
def oscillationBound (p : Parameters) : ℝ := p.D ^ (1/12 : ℝ)
def endpointScale (p : Parameters) : ℝ := closeScale p / 8
def endpointDuration (p : Parameters) : ℝ := p.D⁻¹
def halfMesh (p : Parameters) : ℕ := ⌈p.t / radius p ^ 2⌉₊
def meshCount (p : Parameters) : ℕ := halfMesh p + halfMesh p
def meshDuration (p : Parameters) : ℝ := p.t / (halfMesh p : ℝ)

def clampTime (a : ℝ) : Time :=
  ⟨min 1 (max 0 a), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
def endpointTime (p : Parameters) : Time := clampTime (p.D⁻¹ / (2 * p.t))
def legEndpointTime (p : Parameters) : Time := clampTime (p.D⁻¹ / p.t)
def reverse (a : Time) : Time := ⟨1-a.val, by constructor <;> linarith [a.property.1, a.property.2]⟩
def interval (a b s : Time) : Time :=
  ⟨(1-s.val)*a.val+s.val*b.val, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · nlinarith [a.property.1, a.property.2, b.property.1, b.property.2,
        s.property.1, s.property.2]⟩
def meshTime {q : ℕ} (j : Fin q) (s : Time) : Time :=
  ⟨((j:ℝ)+s.val)/(q:ℝ), by
    have hq : (0:ℝ) < q := by exact_mod_cast j.pos
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) hq.le,
      (div_le_one hq).mpr ?_⟩
    have hj : (j:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast j.isLt
    linarith [s.property.2]⟩
def meshLift {q : ℕ} (j : Fin q) (z : C(Time, R3)) : C(Time, R3) :=
  ⟨fun s => z (meshTime j s), by unfold meshTime; fun_prop⟩

def euclideanDiameterMap (a b : Time) (z : C(Time, R3)) : C(Time × Time, ℝ) :=
  ⟨fun s => Real.sqrt (∑ c : Fin 3,
    (z (interval a b s.1) c - z (interval a b s.2) c)^2), by
      unfold interval
      fun_prop⟩
def euclideanDiameter (a b : Time) (z : C(Time, R3)) : ℝ :=
  ‖euclideanDiameterMap a b z‖
def liftedDiameter (L : Length) (a b : Time) (x : C(Time, Torus L)) : ℝ :=
  euclideanDiameter a b (liftedPath L x)
def regularLift (p : Parameters) (z : C(Time, R3)) : Prop :=
  (∀ j : Fin (meshCount p),
    euclideanDiameter zeroTime oneTime (meshLift j z) / radius p ≤ oscillationBound p) ∧
  ((meshCount p : ℝ)⁻¹ * ∑ j : Fin (meshCount p),
    (1 + euclideanDiameter zeroTime oneTime (meshLift j z) / radius p)^3 ≤ p.Creg) ∧
  euclideanDiameter zeroTime (endpointTime p) z ≤ endpointScale p ∧
  euclideanDiameter (reverse (endpointTime p)) oneTime z ≤ endpointScale p
def meshOscillation (L : Length) (p : Parameters) (x : C(Time, Torus L))
    (j : Fin (meshCount p)) : ℝ :=
  euclideanDiameter zeroTime oneTime (meshLift j (liftedPath L x)) / radius p
def regular (L : Length) (p : Parameters) (x : C(Time, Torus L)) : Prop :=
  (∀ j, meshOscillation L p x j ≤ oscillationBound p) ∧
  ((meshCount p : ℝ)⁻¹ * ∑ j, (1 + meshOscillation L p x j)^3 ≤ p.Creg) ∧
  liftedDiameter L zeroTime (endpointTime p) x ≤ endpointScale p ∧
  liftedDiameter L (reverse (endpointTime p)) oneTime x ≤ endpointScale p

def cellCenter {K : ℕ} (L : Length) (v : Fin 3 → Fin K) : Torus L :=
  fun c => ((v c : ℝ) : AddCircle L.val)
def cell (L : Length) (c : Torus L) : Set (Torus L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact {x | ∀ j, ((AddCircle.equivIco L.val (-L.val/2)) (x j-c j)).val ∈ Ico (-1/2:ℝ) (1/2)}
def starts {N : ℕ} (L : Length) (c : Torus L) (X : Configuration N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ cell L c)
/-- An existential neighbor implements the empty-neighbor convention as well. -/
def closeLabels {N : ℕ} (L : Length) (s : ℝ) (c : Torus L)
    (X : Configuration N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => torusDistance L (X i) c ≤ 5 ∧
    ∃ j : Fin N, j ≠ i ∧ torusDistance L (X i) (X j) ≤ s)
def visits {N : ℕ} (L : Length) (c : Torus L) (i : Fin N)
    (x : ConfigurationPath N L) : Prop := ∃ s : Time, torusDistance L (x s i) c ≤ 12
def visitors {N : ℕ} (L : Length) (c : Torus L)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits L c i x)
def longVisitors {N : ℕ} (L : Length) (c : Torus L)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits L c i x ∧
    1 < liftedDiameter L zeroTime oneTime (particlePath N L x i))

/-- The six tests. Both close counts and the long-visitor count are strict. -/
def certificate {N K : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (x : ConfigurationPath N L) : Prop :=
  p.ell*p.D ≤ ((starts L (cellCenter L v) (x zeroTime)).card : ℝ) ∧
  ((closeLabels L (closeScale p) (cellCenter L v) (x zeroTime)).card : ℝ) < p.theta*p.D ∧
  ((closeLabels L (closeScale p) (cellCenter L v) (x oneTime)).card : ℝ) < p.theta*p.D ∧
  ((visitors L (cellCenter L v) x).card : ℝ) ≤ p.H*p.D ∧
  (∀ i, visits L (cellCenter L v) i x → regular L p (particlePath N L x i)) ∧
  ((longVisitors L (cellCenter L v) x).card : ℝ) < p.theta*p.D

def eligible {N K : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (i : Fin N) (x : ConfigurationPath N L) : Prop :=
  x zeroTime i ∈ cell L (cellCenter L v) ∧
  torusDistance L (x oneTime i) (cellCenter L v) ≤ 3 ∧
  (∀ j, j ≠ i → closeScale p < torusDistance L (x zeroTime i) (x zeroTime j) ∧
    closeScale p < torusDistance L (x oneTime i) (x oneTime j)) ∧
  regular L p (particlePath N L x i) ∧
  ∀ s : Time, torusDistance L (x s i) (cellCenter L v) ≤ 10
def eligibleLabels {N K : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => eligible L p v i x)

/-- Local chart and time conditions used only to identify the donor predicates. -/
def GeometryConditions (L : Length) (p : Parameters) : Prop :=
  0 < p.D ∧ 0 < p.α ∧ 0 < p.t ∧ 0 < p.b ∧
  p.D⁻¹ ≤ p.t ∧ radius p * oscillationBound p < L.val/2 ∧
  endpointScale p < L.val/2 ∧ 2 < L.val

/-- The bound is unconditional under the supplied, named slab law. -/
def jointBound {N K : ℕ} (L : Length) (p : Parameters)
    (μ : Measure (ConfigurationPath N L)) (base : ℝ) : Prop :=
  ∀ A : Finset (Fin 3 → Fin K),
    μ {x | ∀ v ∈ A, ¬certificate L p v x} ≤ ENNReal.ofReal (base ^ A.card)

end SFLean.Full.ThermalLocal

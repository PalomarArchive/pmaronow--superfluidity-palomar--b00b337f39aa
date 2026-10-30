module

public import SFLean.Full.Thermal.Slab.MarkedKernel
public import SFLean.Full.Thermal.Slab.Purification
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

/-! Concrete path-defined partition sums for the SAND handoff.
Fixed occupations have one symmetric species factor and no extra multiplicity.
-/
noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def timeLaw : Measure ℝ := ((Module.Basis.singleton Unit ℝ).addHaar).restrict (Icc 0 1)
def timePotential {N : ℕ} (W : R3 → ℝ) (x : Path N) : ℝ :=
  if Integrable (fun u : ℝ => ∑ i, W (x (clampTime u) i)) timeLaw
    then ∫ u, ∑ i, W (x (clampTime u) i) ∂timeLaw else 0
def fieldKernel (g : Geometry) (N : ℕ) (r u : ℝ) (W : R3 → ℝ)
    (X Y : Start N) : ℝ≥0∞ :=
  ∫⁻ x in survival g N r, ENNReal.ofReal (Real.exp (u*timePotential W x))
    ∂freeBridge g N u X Y
def fieldPartition (q : Parameters) (J : ℕ) (W : R3 → ℝ) : ℝ≥0∞ :=
  (J.factorial : ℝ≥0∞)⁻¹ * ∫⁻ X, ∑ pi : Equiv.Perm (Fin J),
    fieldKernel q.geometry J (radius q) (beta q) W X (fun i => X (pi i))
      ∂positionLaw q.geometry J
def colorNormalization (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ)
    (A : Finset Site) (nstar : ℕ) (x : R3) : ℝ :=
  (1/2 : ℝ)*Real.log (1+∑ n ∈ Finset.range (nstar+1),
    eta k q E lam n*cutoff q.geometry A n x^2)
def colorField (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ)
    (A : Finset Site) (nstar : ℕ) (x : R3) : ℝ :=
  2*colorNormalization k q E lam A nstar x/delta q +
    3*‖fderiv ℝ (colorNormalization k q E lam A nstar) x‖^2
def auxiliaryFieldKernel (g : Geometry) (A : Finset Site) (n : ℕ) (u : ℝ)
    (W : R3 → ℝ) (y z : R3) : ℝ≥0∞ :=
  ∫⁻ x in {w | ∀ a : Time, w a 0 ∈ neighborhood g A n},
    ENNReal.ofReal (Real.exp (u*timePotential W x))
    ∂freeBridge g 1 (3*u) (fun _ => y) (fun _ => z)
def idealCanonical (g : Geometry) (A : Finset Site) (n J : ℕ) (u M : ℝ)
    (W : R3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-u*M*J))*(J.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ X, ∑ pi : Equiv.Perm (Fin J),
      ∏ i : Fin J, auxiliaryFieldKernel g A n u W (X i) (X (pi i))
      ∂positionLaw g J
def idealGrand (k : KernelConstants) (q : Parameters) (A : Finset Site) (n : ℕ) : ℝ≥0∞ :=
  ∑' J : ℕ, idealCanonical q.geometry A n J (beta q) (gap k q n/2) (fun _ => 0)
def coloredPartition (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ)
    (A : Finset Site) (nstar : ℕ) : ℝ≥0∞ :=
  ∑ occ : Fin (nstar+1) → Fin (q.N+1),
    if (∑ n, (occ n : ℕ)) ≤ q.N then
      fieldPartition q (q.N-∑ n, (occ n : ℕ)) (colorField k q E lam A nstar) *
        ∏ n : Fin (nstar+1), idealCanonical q.geometry A n (occ n) (beta q)
          (gap k q n) (colorField k q E lam A nstar)
    else 0

def markedStatistic (s : Spatial) (q : Parameters) (E : Event) (A : Finset Site)
    (x : Path q.N) : ℝ :=
  ∑ i, if pathEvent s q E (particle x i) then (visitsTo q.geometry A (particle x i) : ℝ) else 0
def markedMoment (s : Spatial) (q : Parameters) (E : Event) (A : Finset Site)
    (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (lam*markedStatistic s q E A x)) ∂purifiedPaths q
def truncatedMoment (s : Spatial) (q : Parameters) (E : Event) (A : Finset Site)
    (lam : ℝ) (nstar : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ∏ i, (1+ENNReal.ofReal (Real.exp (lam*visitsTo q.geometry A (particle x i))-1)*
    if pathEvent s q E (particle x i) ∧ exitCount (particle x i) ≤ nstar then 1 else 0)
    ∂purifiedPaths q
def smallness (k : KernelConstants) (q : Parameters) (E : Event) (lam C0 : ℝ) : Prop :=
  Summable (eta k q E lam) ∧
  Summable (fun n : ℕ => ((n:ℝ)+1)^3*eta k q E lam n) ∧
  (C0/delta q)*(∑' n, eta k q E lam n) ≤ 1
def remainder (k : KernelConstants) (q : Parameters) (C : ℝ) : ℝ :=
  C*delta q*q.T*(heatCorrection q.geometry+q.T^(3/2:ℝ))*gapSum k q
def momentCost (k : KernelConstants) (q : Parameters) (E : Event) (lam C : ℝ)
    (A : Finset Site) : ℝ :=
  (C*density q*weightedEta k q E lam+remainder k q C)*A.card

def boundedField (g : Geometry) (W : R3 → ℝ) : Prop :=
  Measurable W ∧ (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
    (match g with
    | .torus L => ∀ x (v : Fin 3 → ℤ), W (x+L.val • integerVector v) = W x
    | .container _ => True)
def fieldEquilibrium (q : Parameters) (J : ℕ) (W : R3 → ℝ) : Measure (Start J) :=
  (positionLaw q.geometry J).withDensity fun X =>
    (fieldPartition q J W)⁻¹*(J.factorial : ℝ≥0∞)⁻¹*
      ∑ pi : Equiv.Perm (Fin J),
        fieldKernel q.geometry J (radius q) (beta q) W X (fun i => X (pi i))
def CanonicalPositivityStatement (q : Parameters) : Prop :=
  ∀ J, J ≤ q.N → ∀ W, boundedField q.geometry W →
    0 < fieldPartition q J W ∧ fieldPartition q J W < ⊤
def RemovalStatement (q : Parameters) (Cinc : ℝ) : Prop :=
  ∀ J, J ≤ q.N → partitionAt q.geometry J (radius q) (beta q)/partition q ≤
    ENNReal.ofReal (Real.exp (beta q*Cinc*q.alpha*(q.N-J)))
def FieldDensityStatement (q : Parameters) (C : ℝ) : Prop :=
  ∀ J, J ≤ q.N → ∀ W, boundedField q.geometry W → ∀ A : Finset Site,
    latticeSet q.geometry A →
    (∫⁻ X, ENNReal.ofReal (∑ v ∈ A, (count q.geometry v X : ℝ))
      ∂fieldEquilibrium q J W) ≤ ENNReal.ofReal (C*density q*A.card)
/-- Explicit pointwise inputs from Sections 3--4; there is no temperature premise here. -/
def ThermalInputsStatement (s : Spatial) (k : KernelConstants) (C : ℝ) (q : Parameters) : Prop :=
  CanonicalPositivityStatement q ∧ FieldDensityStatement q (C/100000000) ∧
    ∃ Cinc : ℝ, 0 ≤ Cinc ∧ Cinc*(2*s.alpha0)+1 ≤ k.m0/4 ∧ RemovalStatement q Cinc

/-- Output of colored kernel domination, trace Holder, compression, and sandwich. -/
def ColoredComparisonStatement (s : Spatial) (k : KernelConstants) : Prop :=
  MarkedKernelStatement s k → ∀ q E lam A nstar,
    basicRanges q → alphaWindow s q → scaleRanges s q → k.floor q.t ≤ density q →
    A.Nonempty → latticeSet q.geometry A → 0 < lam → PositivePartitionStatement q →
    truncatedMoment s q E A lam nstar ≤
      (coloredPartition k q E lam A nstar/partition q)^(delta q*q.T)

/-- Original-color field response, exact species sum, removal, and ideal grand traces. -/
def ColoredPartitionEstimateStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ q E lam A nstar, basicRanges q → alphaWindow s q → scaleRanges s q →
    k.floor q.t ≤ density q → A.Nonempty → latticeSet q.geometry A → 0 < lam →
    PositivePartitionStatement q → ThermalInputsStatement s k C q → smallness k q E lam C0 →
    (coloredPartition k q E lam A nstar/partition q)^(delta q*q.T) ≤
      ENNReal.ofReal (Real.exp (momentCost k q E lam C A))
def MomentTruncationStatement (s : Spatial) : Prop :=
  ∀ q E A lam, 0 < lam → markedMoment s q E A lam =
    ⨆ nstar : ℕ, truncatedMoment s q E A lam nstar

end SFLean.Full.Thermal.Slab

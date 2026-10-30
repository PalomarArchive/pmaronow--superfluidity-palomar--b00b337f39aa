module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.Full.Contrib.AMM.OperatorLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM
open Thermal.Slab
open SFLean.Full.Defs.Paths (R3)

def FieldDerivativeSupplyStatement : Prop :=
  ∀ q : SUPT.Job, Fix2.THM2.FieldDerivativeStatementV2 (SUPT.native q)

def FieldEnvelopeStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ x : R3,
    0 ≤ field a x ∧ field a x ≤ (100/delta (SUPT.native a.q))*
      ∑ n : Fin (a.nstar+1), eta a.k (SUPT.native a.q) a.E a.lam n *
        (neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n).indicator (fun _ => 1) x

def FieldExpectationStatement : Prop :=
  NeighborhoodCoverSupplyStatement → FieldEnvelopeStatement →
    ∀ a : Application, a.Valid → ∀ C : ℝ,
    ThermalInputsStatement (SUPT.spatial a.s) a.k C (SUPT.native a.q) →
    boundedField (SUPT.native a.q).geometry (field a) →
    ∀ J, J ≤ a.q.N → ∀ u ∈ Icc (0:ℝ) 1,
    Integrable (fun X => ∑ i : Fin J, field a (X i))
      (fieldEquilibrium (SUPT.native a.q) J (fun x => u*field a x)) ∧
    (∫ X, ∑ i : Fin J, field a (X i)
      ∂fieldEquilibrium (SUPT.native a.q) J (fun x => u*field a x)) ≤
      (C/delta (SUPT.native a.q))*SUPT.density a.q*a.A.card*
        finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar

def FieldIntegrationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ C : ℝ,
    ThermalInputsStatement (SUPT.spatial a.s) a.k C (SUPT.native a.q) →
    boundedField (SUPT.native a.q).geometry (field a) →
    FieldDerivativeStatement (SUPT.native a.q) →
    (∀ J, J ≤ a.q.N → ∀ u ∈ Icc (0:ℝ) 1,
      (∫ X, ∑ i : Fin J, field a (X i)
        ∂fieldEquilibrium (SUPT.native a.q) J (fun x => u*field a x)) ≤
        (C/delta (SUPT.native a.q))*SUPT.density a.q*a.A.card*
          finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar) →
    ∀ J, J ≤ a.q.N → fieldPartition (SUPT.native a.q) J (field a) ≤
      ENNReal.ofReal (Real.exp ((beta (SUPT.native a.q)/delta (SUPT.native a.q))*
        C*SUPT.density a.q*a.A.card*finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar))*
        partitionAt (SUPT.native a.q).geometry J (radius (SUPT.native a.q))
          (beta (SUPT.native a.q))

def OccupationEnumerationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ, boundedField (SUPT.native a.q).geometry W →
    coloredLoop a W = ∑ o : Fin (a.nstar+1) → Fin (a.q.N+1),
      if occupationTotal a o ≤ a.q.N then occupationLoop a W o else 0

def OccupationFactorizationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ, boundedField (SUPT.native a.q).geometry W →
    ∀ o : Fin (a.nstar+1) → Fin (a.q.N+1), occupationTotal a o ≤ a.q.N →
    occupationLoop a W o = fieldPartition (SUPT.native a.q) (a.q.N-occupationTotal a o) W *
      ∏ n : Fin (a.nstar+1), idealCanonical (SUPT.native a.q).geometry (sites a.q a.A)
        n (o n) (beta (SUPT.native a.q)) (gap a.k (SUPT.native a.q) n) W

def TimePotentialBoundStatement : Prop :=
  ∀ g W, boundedField g W → ∀ N (x : Path N),
    0 ≤ timePotential W x ∧ timePotential W x ≤ N

def CanonicalPaymentStatement : Prop :=
  TimePotentialBoundStatement → ∀ a : Application, a.Valid → ∀ Ci : ℝ, 0 ≤ Ci →
    MarkedCanonicalPaymentStatement a.k (SUPT.native a.q) Ci

def AuxiliaryHeatTraceStatement : Prop :=
  ∃ Ch : ℝ, 0 < Ch ∧ ∀ q : SUPT.Job, basicRanges (SUPT.native q) →
    ∀ (A : Finset Site) n u, A.Nonempty → latticeSet (SUPT.native q).geometry A → 0 < u →
    auxiliaryTrace (SUPT.native q) A n u ≤ ENNReal.ofReal
      (Ch*A.card*((n:ℝ)+1)^3*(heatCorrection (SUPT.native q).geometry+u^(-3/2:ℝ)))

def cycleTerm (k : KernelConstants) (q : Parameters) (A : Finset Site) (n m : ℕ) : ℝ :=
  Real.exp (-((m:ℝ)+1)*beta q*gap k q n/2)/((m:ℝ)+1)*
    (auxiliaryTrace q A n (((m:ℝ)+1)*beta q)).toReal

def cycleProduct (q : Parameters) (A : Finset Site) (n J : ℕ)
    (π : Equiv.Perm (Fin J)) : ℝ≥0∞ :=
  (auxiliaryTrace q A n (beta q))^(J-π.support.card) *
    ∏ c ∈ π.cycleFactorsFinset, auxiliaryTrace q A n ((c.support.card:ℝ)*beta q)

def CanonicalCycleStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ n J : ℕ,
    idealCanonical (SUPT.native a.q).geometry (sites a.q a.A) n J
      (beta (SUPT.native a.q)) (gap a.k (SUPT.native a.q) n/2) (fun _ => 0) =
    ENNReal.ofReal (Real.exp (-beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n/2*J))*
      (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
        cycleProduct (SUPT.native a.q) (sites a.q a.A) n J π

def coefficient (k : KernelConstants) (q : Parameters) (A : Finset Site) (n J : ℕ) : ℝ≥0∞ :=
  ∑ o : Fin J → Fin (J+1),
    if (∑ m, (m.val+1)*(o m).val) = J then
      ∏ m : Fin J, ENNReal.ofReal (cycleTerm k q A n m)^((o m).val) /
        ((o m).val.factorial : ℝ≥0∞) else 0

def CycleIndexStatement : Prop :=
  AuxiliaryHeatTraceStatement → CanonicalCycleStatement →
    ∀ a : Application, a.Valid → ∀ n J : ℕ,
    idealCanonical (SUPT.native a.q).geometry (sites a.q a.A) n J
      (beta (SUPT.native a.q)) (gap a.k (SUPT.native a.q) n/2) (fun _ => 0) =
        coefficient a.k (SUPT.native a.q) (sites a.q a.A) n J

def GrandExponentialStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ n : ℕ,
    (∀ J, idealCanonical (SUPT.native a.q).geometry (sites a.q a.A) n J
      (beta (SUPT.native a.q)) (gap a.k (SUPT.native a.q) n/2) (fun _ => 0) =
        coefficient a.k (SUPT.native a.q) (sites a.q a.A) n J) →
    Summable (cycleTerm a.k (SUPT.native a.q) (sites a.q a.A) n) →
    idealGrand a.k (SUPT.native a.q) (sites a.q a.A) n =
      ENNReal.ofReal (Real.exp (∑' m, cycleTerm a.k (SUPT.native a.q) (sites a.q a.A) n m))

def CycleSeriesBoundStatement : Prop :=
  AuxiliaryHeatTraceStatement → ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ C, Cmin ≤ C →
    ∀ a : Application, a.Valid → ∀ n : ℕ, 1 ≤ beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n/2 →
    Summable (cycleTerm a.k (SUPT.native a.q) (sites a.q a.A) n) ∧
    (∑' m, cycleTerm a.k (SUPT.native a.q) (sites a.q a.A) n m) ≤
      C*a.A.card*((n:ℝ)+1)^3*
        (heatCorrection (SUPT.native a.q).geometry+a.q.T.val^(3/2:ℝ))*
        Real.exp (-(a.k.m0+n)/(2*delta (SUPT.native a.q)*a.q.T.val))

def GapSummabilityStatement : Prop :=
  ∀ q : Parameters, basicRanges q → ∀ k, kernelConstantsValid k →
    Summable (fun n : ℕ => ((n:ℝ)+1)^3*Real.exp (-(k.m0+n)/(2*delta q*q.T)))

def MomentTruncationStatement : Prop := ∀ s : Spatial, Thermal.Slab.MomentTruncationStatement s

end SFLean.Full.Contrib.AMM

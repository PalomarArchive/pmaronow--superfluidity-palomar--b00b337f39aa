module

public import SFLean.Full.Contrib.CMM.KernelLeaves
public import SFLean.Full.Contrib.CMM.OperatorLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CMM
open Thermal.Slab
open SFLean.Full.Defs.Paths (R3)

def FieldDerivativeSupplyStatement : Prop :=
  ∀ q : Parameters, Fix2.THM2.FieldDerivativeStatementV2 q

def FieldEnvelopeStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ x : R3,
    0 ≤ field a x ∧ field a x ≤ (100/delta a.q)*
      ∑ n : Fin (a.nstar+1), eta a.constants a.q a.event a.lam n *
        (neighborhood a.q.geometry (a.sites) n).indicator (fun _ => 1) x

def FieldExpectationStatement : Prop :=
  NeighborhoodCoverSupplyStatement → FieldEnvelopeStatement →
    ∀ a : Application, a.Valid → ∀ C : ℝ,
    ThermalInputsStatement a.s a.constants C a.q →
    boundedField a.q.geometry (field a) →
    ∀ J, J ≤ a.q.N → ∀ u ∈ Icc (0:ℝ) 1,
    Integrable (fun X => ∑ i : Fin J, field a (X i))
      (fieldEquilibrium a.q J (fun x => u*field a x)) ∧
    (∫ X, ∑ i : Fin J, field a (X i)
      ∂fieldEquilibrium a.q J (fun x => u*field a x)) ≤
      (C/delta a.q)*density a.q*a.sites.card*
        finiteEta a.constants a.q a.event a.lam a.nstar

def FieldIntegrationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ C : ℝ,
    ThermalInputsStatement a.s a.constants C a.q →
    boundedField a.q.geometry (field a) →
    FieldDerivativeStatement a.q →
    (∀ J, J ≤ a.q.N → ∀ u ∈ Icc (0:ℝ) 1,
      (∫ X, ∑ i : Fin J, field a (X i)
        ∂fieldEquilibrium a.q J (fun x => u*field a x)) ≤
        (C/delta a.q)*density a.q*a.sites.card*
          finiteEta a.constants a.q a.event a.lam a.nstar) →
    ∀ J, J ≤ a.q.N → fieldPartition a.q J (field a) ≤
      ENNReal.ofReal (Real.exp ((beta a.q/delta a.q)*
        C*density a.q*a.sites.card*finiteEta a.constants a.q a.event a.lam a.nstar))*
        partitionAt a.q.geometry J (radius a.q)
          (beta a.q)

def OccupationEnumerationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ, boundedField a.q.geometry W →
    coloredLoop a W = ∑ o : Fin (a.nstar+1) → Fin (a.q.N+1),
      if occupationTotal a o ≤ a.q.N then occupationLoop a W o else 0

def OccupationFactorizationStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ, boundedField a.q.geometry W →
    ∀ o : Fin (a.nstar+1) → Fin (a.q.N+1), occupationTotal a o ≤ a.q.N →
    occupationLoop a W o = fieldPartition a.q (a.q.N-occupationTotal a o) W *
      ∏ n : Fin (a.nstar+1), idealCanonical a.q.geometry (a.sites)
        n (o n) (beta a.q) (gap a.constants a.q n) W

def TimePotentialBoundStatement : Prop :=
  ∀ g W, boundedField g W → ∀ N (x : Path N),
    0 ≤ timePotential W x ∧ timePotential W x ≤ N

def CanonicalPaymentStatement : Prop :=
  TimePotentialBoundStatement → ∀ a : Application, a.Valid → ∀ Ci : ℝ, 0 ≤ Ci →
    MarkedCanonicalPaymentStatement a.constants a.q Ci

def AuxiliaryHeatTraceStatement : Prop :=
  ∃ Ch : ℝ, 0 < Ch ∧ ∀ q : Parameters, basicRanges q →
    ∀ (A : Finset Site) n u, A.Nonempty → latticeSet q.geometry A → 0 < u →
    auxiliaryTrace q A n u ≤ ENNReal.ofReal
      (Ch*A.card*((n:ℝ)+1)^3*(heatCorrection q.geometry+u^(-3/2:ℝ)))

def CanonicalCycleStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ n J : ℕ,
    idealCanonical a.q.geometry (a.sites) n J
      (beta a.q) (gap a.constants a.q n/2) (fun _ => 0) =
    ENNReal.ofReal (Real.exp (-beta a.q*gap a.constants a.q n/2*J))*
      (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
        cycleProduct a.q (a.sites) n J π

def CycleIndexStatement : Prop :=
  AuxiliaryHeatTraceStatement → CanonicalCycleStatement →
    ∀ a : Application, a.Valid → ∀ n J : ℕ,
    idealCanonical a.q.geometry (a.sites) n J
      (beta a.q) (gap a.constants a.q n/2) (fun _ => 0) =
        coefficient a.constants a.q (a.sites) n J

def GrandExponentialStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ n : ℕ,
    (∀ J, idealCanonical a.q.geometry (a.sites) n J
      (beta a.q) (gap a.constants a.q n/2) (fun _ => 0) =
        coefficient a.constants a.q (a.sites) n J) →
    Summable (cycleTerm a.constants a.q (a.sites) n) →
    idealGrand a.constants a.q (a.sites) n =
      ENNReal.ofReal (Real.exp (∑' m, cycleTerm a.constants a.q (a.sites) n m))

def CycleSeriesBoundStatement : Prop :=
  AuxiliaryHeatTraceStatement → ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ C, Cmin ≤ C →
    ∀ a : Application, a.Valid → ∀ n : ℕ, 1 ≤ beta a.q*gap a.constants a.q n/2 →
    Summable (cycleTerm a.constants a.q (a.sites) n) ∧
    (∑' m, cycleTerm a.constants a.q (a.sites) n m) ≤
      C*a.sites.card*((n:ℝ)+1)^3*
        (heatCorrection a.q.geometry+a.q.T^(3/2:ℝ))*
        Real.exp (-(a.constants.m0+n)/(2*delta a.q*a.q.T))

def GapSummabilityStatement : Prop :=
  ∀ q : Parameters, basicRanges q → ∀ k, kernelConstantsValid k →
    Summable (fun n : ℕ => ((n:ℝ)+1)^3*Real.exp (-(k.m0+n)/(2*delta q*q.T)))

def MomentTruncationStatement : Prop := ∀ s : Spatial, Thermal.Slab.MomentTruncationStatement s

end SFLean.Full.Contrib.CMM

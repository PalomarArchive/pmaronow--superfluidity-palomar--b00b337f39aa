module

public import SFLean.Full.Contrib.SUPT.Residuals
public import SFLean.Full.Fix2.THM1.Families

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.ACAL
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def energyParameters (q : SUPT.Job) : Parameters :=
  ⟨.torus (SUPT.length q), q.N, q.alpha, q.T.val⟩

def projectConfiguration (q : SUPT.Job) (X : Config q.N) :
    Paths.Configuration q.N (SUPT.length q) :=
  fun i c => (X i c : AddCircle (SUPT.length q).val)

def site {K : ℕ} (v : Fin 3 → Fin K) : Site := fun c => (v c).val

def sites (q : SUPT.Job) (A : Finset (Fin 3 → Fin q.K.val)) : Finset Site :=
  A.image site

def TorusJetDictionaryStatement : Prop := TorusJetIdentificationStatement

/-- Equality of the spectral position law and the prescribed quotient-path endpoint law. -/
def EquilibriumDictionaryStatement : Prop :=
  TorusJetDictionaryStatement → SUPT.ScalarFKStatement → SUPT.ProductTraceStatement →
  ∀ q : SUPT.Job, 100 ≤ q.K.val → parametersValid (energyParameters q) →
    ∀ d : ThermalData (energyParameters q).geometry,
      SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 (energyParameters q) d →
      (equilibriumLaw (energyParameters q) d).map (projectConfiguration q) = SUPT.equilibrium q

/-- The half-open periodic cells have the same labels in the two implementations. -/
def CellDictionaryStatement : Prop :=
  ∀ q : SUPT.Job, 100 ≤ q.K.val → ∀ v : Fin 3 → Fin q.K.val, ∀ X : Config q.N,
    cellCount (energyParameters q).geometry Finset.univ (site v) X =
      (Thermal.starts (SUPT.length q) (Thermal.cellCenter (SUPT.length q) v)
        (projectConfiguration q X)).card

/-- The close statistic uses precisely the same distance and endpoint inequalities. -/
def CloseDictionaryStatement : Prop :=
  ∀ (s : SpatialData) (q : SUPT.Job) (v : Fin 3 → Fin q.K.val) (X : Config q.N),
    closeCount (energyParameters q).geometry (site v) (scale (energyParameters q) s.b) X =
      (Thermal.closeLabels (SUPT.length q) (Thermal.closeScale (SUPT.params s q 0))
        (Thermal.cellCenter (SUPT.length q) v) (projectConfiguration q X)).card

def SpatialEventMeasurabilityStatement : Prop :=
  ∀ (s : SpatialData) (q : SUPT.Job) (A : Finset (Fin 3 → Fin q.K.val)),
    MeasurableSet {X | ∀ v ∈ A, SUPT.low s q v X} ∧
    MeasurableSet {X | ∀ v ∈ A, SUPT.close s q v X}

def TiltPositionStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ G, multiplierValid p.geometry p.N G →
      Integrable (fun X => Real.exp (2*G X)) (equilibriumLaw p d) → 0 < tiltMoment p d G →
      ∀ sigma : State p.geometry p.N, stateValid (radius p) univ sigma →
        tiltRelation p d G sigma →
        positionLaw sigma = (equilibriumLaw p d).withDensity
          (fun X => ENNReal.ofReal (Real.exp (2*G X)/tiltMoment p d G))

end SFLean.Full.Contrib.ACAL

module

public import SFLean.Full.Contrib.SUPT.Scales
public import SFLean.Full.Fix2.THM1.Penalty
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

def energy (q : SUPT.Job) : Parameters :=
  ⟨.torus (SUPT.length q), q.N, q.alpha, q.T.val⟩

def configEquiv (J : ℕ) : Config J ≃ᵐ SFLean.Full.Defs.Paths.Start J :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 Point

def fieldOnCell (W : SFLean.Full.Defs.Paths.R3 → ℝ) : Point → ℝ :=
  fun x => W (WithLp.toLp 2 x)

def loopWeight (q : SUPT.Job) (J : ℕ) (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (X : SFLean.Full.Defs.Paths.Start J) : ℝ≥0∞ :=
  (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    Thermal.Slab.fieldKernel (SUPT.native q).geometry J
      (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q)) W
      X (fun i => X (π i))

def halfWeight (q : SUPT.Job) (J : ℕ) (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (X Y : Config J) : ℝ≥0∞ :=
  (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    Thermal.Slab.fieldKernel (SUPT.native q).geometry J
      (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q)/2) W
      (configEquiv J X) (fun i => configEquiv J Y (π i))

def ParameterDictionaryStatement : Prop :=
  ∀ s, SUPT.BaseSpatial s → ∀ q, SUPT.InRange s 3 q →
    parametersValid (energy q) ∧ alphaWindow (energy q) s.alpha0 ∧
      temperatureWindow .logarithmic (energy q) s.alpha0

def ConfigurationLawStatement : Prop :=
  ∀ q : SUPT.Job, ∀ J : ℕ,
    MeasurePreserving (configEquiv J) (configLaw (energy q).geometry J)
      (Thermal.Slab.positionLaw (SUPT.native q).geometry J)

def TorusJetDictionaryStatement : Prop := TorusJetIdentificationStatement

def CellDictionaryStatement : Prop :=
  ∀ q : SUPT.Job, 100 ≤ q.K.val → ∀ J (A : Finset Site),
    Thermal.Slab.latticeSet (SUPT.native q).geometry A →
    Thermal.Spatial.sitesValid (energy q).geometry A ∧
    ∀ X : Config J,
      (∑ v ∈ A, (Thermal.Slab.count (SUPT.native q).geometry v
        (configEquiv J X) : ℝ)) = Thermal.Spatial.cellTotal (energy q).geometry A X

def WeakBasisStatement : Prop :=
  TorusJetDictionaryStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    Fix2.THM1.WeakEigenbasisStatementV2 (energy q)

def MinmaxIdentificationStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ e : SpectralWitness (energy q).geometry,
      Thermal.Energy.MinmaxIdentificationStatement (energy q) e

def VacuumStatement : Prop :=
  ∀ q : SUPT.Job, ∃ u : Jet (energy q).geometry 0,
    u ∈ formDomain (energy q).geometry (radius (energy q)) 0 univ true ∧
      ‖u.1‖ = 1 ∧ kinetic u = 0

/-- A represented half-time row, with finiteness before real conversion. -/
def rowRepresents (q : SUPT.Job) (J : ℕ) (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (R : Config J → Scalar (energy q).geometry J) : Prop :=
  ∀ᵐ X ∂configLaw (energy q).geometry J, ∀ᵐ Y ∂configLaw (energy q).geometry J,
    halfWeight q J W X Y ≠ ⊤ ∧ R X Y = ((halfWeight q J W X Y).toReal : ℂ)

/-- Actual bounded-field heat rows, their carrier, and eigen-coefficients. -/
def FieldRowsStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ d : ThermalData (energy q).geometry, MinmaxBasisStatement (energy q) d →
    HeatSummabilityStatement (energy q) → ∀ J, 0 < J → J ≤ q.N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∃ R : Config J → Scalar (energy q).geometry J, rowRepresents q J W R ∧
      ∀ᵐ X ∂configLaw (energy q).geometry J,
        R X ∈ scalarCarrier (energy q).geometry (radius (energy q)) J true ∧
        ∀ k, inner ℂ (R X) (d.eigenjet J (fieldOnCell W) k).1 =
          (Real.exp (-(spectralLevel (energy q).geometry (radius (energy q)) J
            (fieldOnCell W) k).toReal/(2*q.T.val)) : ℂ) *
              (d.eigenjet J (fieldOnCell W) k).1 X

/-- Bridge splitting for the prescribed representative on the diagonal. -/
def FieldConvolutionStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ q.N →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∀ R : Config J → Scalar (energy q).geometry J, rowRepresents q J W R →
      ∀ᵐ X ∂configLaw (energy q).geometry J,
        loopWeight q J W (configEquiv J X) = ENNReal.ofReal (‖R X‖^2)

/-- Normalize the spectral diagonal using the positive-time product formula.
The vacuum is covered by the supplied unit vacuum vector. -/
def FieldGibbsLawStatement : Prop :=
  ConfigurationLawStatement → FieldRowsStatement → FieldConvolutionStatement →
  SUPT.ScalarFKStatement → SUPT.ProductTraceStatement →
  ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ d : ThermalData (energy q).geometry,
    MinmaxBasisStatement (energy q) d → Fix2.THM1.VacuumNormalizationStatementV2 (energy q) d →
    HeatSummabilityStatement (energy q) → Thermal.Energy.GibbsStateStatement (energy q) d →
    ∀ J, J ≤ q.N → nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
      (positionLaw (gibbs (energy q) d J (fieldOnCell W))).map (configEquiv J) =
        Thermal.Slab.fieldEquilibrium (SUPT.native q) J W

def HeatComparisonStatement : Prop := Fix2.THM1.HeatComparisonStatementV2

def KineticEntropyStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ Thermal.Energy.KineticEntropyStatement (1/3) C

def GibbsStateStatement : Prop :=
  KineticEntropyStatement → ∀ q : SUPT.Job, ∀ d : ThermalData (energy q).geometry,
    Fix2.THM1.GibbsStateStatementV2 (energy q) d

def GibbsEqualityStatement : Prop :=
  ∀ q : SUPT.Job, ∀ d : ThermalData (energy q).geometry,
    Fix2.THM1.GibbsEqualityStatementV2 (energy q) d

def GibbsVariationStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) → Thermal.Energy.GibbsVariationStatement (energy q)

end SFLean.Full.Contrib.AFD

module

public import SFLean.Full.Contrib.AFD.Localization
public import SFLean.W.THX002.StateEntropy
public import SFLean.Full.Entropy.Sectors

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD29
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Coordinate maps and operators only; their properties are separate predicates. -/
structure ColorCoordinates (g : Geometry) (J : ℕ) where
  input : Scalar g J →ₗᵢ[ℂ] Entropy.Hilbert ℕ
  projection : Fin (J+1) → Entropy.Operator ℕ
  joint : Fin (J+1) → Entropy.Operator (ℕ × ℕ)
  jointImage : Fin (J+1) → Entropy.Hilbert (ℕ × ℕ) →ₗᵢ[ℂ] Entropy.Hilbert ℕ
  insideImage : (j : Fin (J+1)) → Scalar g j.val →ₗᵢ[ℂ] Entropy.Hilbert ℕ
  outsideImage : (j : Fin (J+1)) → Scalar g (J-j.val) →ₗᵢ[ℂ] Entropy.Hilbert ℕ

def encodedInput {g : Geometry} {J : ℕ} (d : ColorCoordinates g J) (σ : State g J) :
    Entropy.Operator ℕ :=
  Entropy.isometricImage d.input (W.THX002.stateOperator σ)

def encodedInside {g : Geometry} {J : ℕ} (d : ColorCoordinates g J)
    (l : LocalizationData g J) (j : Fin (J+1)) : Entropy.Operator ℕ :=
  Entropy.isometricImage (d.insideImage j) (W.THX002.stateOperator (l.inside j))

def encodedOutside {g : Geometry} {J : ℕ} (d : ColorCoordinates g J)
    (l : LocalizationData g J) (j : Fin (J+1)) : Entropy.Operator ℕ :=
  Entropy.isometricImage (d.outsideImage j) (W.THX002.stateOperator (l.outside j))

def coordinateFrame {g : Geometry} {n : ℕ}
    (U : Scalar g n →ₗᵢ[ℂ] Entropy.Hilbert ℕ) (a : ℕ) : Scalar g n :=
  U.toContinuousLinearMap.adjoint (Entropy.coordinateBasis ℕ a)

abbrev ColorConfig (J : ℕ) (j : Fin (J+1)) := Config j.val × Config (J-j.val)

def colorConfigLaw (g : Geometry) (J : ℕ) (j : Fin (J+1)) :
    Measure (ColorConfig J j) :=
  (configLaw g j.val).prod (configLaw g (J-j.val))

def productFrame {g : Geometry} {J : ℕ} (d : ColorCoordinates g J)
    (j : Fin (J+1)) (a : ℕ × ℕ) (X : ColorConfig J j) : ℂ :=
  coordinateFrame (d.insideImage j) a.1 X.1 *
    coordinateFrame (d.outsideImage j) a.2 X.2

def jointKernelIntegrand {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (d : ColorCoordinates g J) (j : Fin (J+1)) (a b : ℕ × ℕ)
    (Z : ColorConfig J j × ColorConfig J j) : ℂ :=
  star (productFrame d j a Z.1) * sectorKernel σ m j.val
    (joinConfig (Nat.le_of_lt_succ j.isLt) Z.1.1 Z.1.2)
    (joinConfig (Nat.le_of_lt_succ j.isLt) Z.2.1 Z.2.2) * productFrame d j b Z.2

/-- The conditional joint operator represents the specified physical sector kernel. -/
def ColorJointKernelRepresents {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (d : ColorCoordinates g J) (j : Fin (J+1)) (w : ℝ) : Prop :=
  0 < w ∧ ∀ a b : ℕ × ℕ,
    Integrable (jointKernelIntegrand σ m d j a b)
      ((colorConfigLaw g J j).prod (colorConfigLaw g J j)) ∧
    inner ℂ (Entropy.coordinateBasis _ a)
      (d.joint j (Entropy.coordinateBasis _ b)) =
      (w : ℂ)⁻¹ * ∫ Z, jointKernelIntegrand σ m d j a b
        Z ∂(colorConfigLaw g J j).prod (colorConfigLaw g J j)

/-- Register projections, their exact weights, and the actual conditional kernels. -/
def ColorDilationRelation {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (l : LocalizationData g J) (d : ColorCoordinates g J) : Prop :=
  Entropy.OrthogonalSectors d.projection ∧
  (∀ j, Entropy.sectorWeight (Entropy.coordinateBasis _) d.projection
    (encodedInput d σ) j = l.weight j) ∧
  ∀ j, 0 < l.weight j →
    Entropy.Density (Entropy.coordinateBasis _) (d.joint j) ∧
    Entropy.sectorState (Entropy.coordinateBasis _) d.projection (encodedInput d σ) j =
      Entropy.isometricImage (d.jointImage j) (d.joint j) ∧
    ColorJointKernelRepresents σ m d j (l.weight j)

/-- Construct the coordinate realization of the normalized color isometry. -/
def ColorDilationStatement : Prop :=
  AFD.ColorIsometryStatement →
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l,
    masksValid (AFD.energy q).geometry O m →
    stateValid (radius (AFD.energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid (AFD.energy q) O l →
    ∃ d : ColorCoordinates (AFD.energy q).geometry J, ColorDilationRelation σ m l d

/-- Convert represented sector kernels and physical integral marginals to coordinate traces. -/
def ColorPartialTraceStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l
      (d : ColorCoordinates (AFD.energy q).geometry J),
    masksValid (AFD.energy q).geometry O m →
    stateValid (radius (AFD.energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid (AFD.energy q) O l →
    ColorDilationRelation σ m l d → ∀ j, 0 < l.weight j →
      Entropy.Marginal (Equiv.refl _) (d.joint j) (encodedInside d l j) ∧
      Entropy.Marginal (Equiv.prodComm ℕ ℕ) (d.joint j) (encodedOutside d l j)

end SFLean.Full.Contrib.AFD29

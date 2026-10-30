module

public import SFLean.Full.Normal.Vocabulary
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Step 1 is valid for every ratio a/L; the balls can wrap around the torus. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def centeredCube (L : Length) : Set R3 := {z | ∀ c, z c ∈ Ico (-L.val / 2) (L.val / 2)}
def centeredLaw (L : Length) : Measure R3 :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar).restrict (centeredCube L)
def centeredProject (L : Length) (x : Torus L) (z : R3) : Torus L :=
  fun c => x c + (z c : AddCircle L.val)

/-- P:1675, centered cube quotient, with named source and target laws. -/
def CenteredCubeStatement : Prop :=
  ∀ L x, MeasurePreserving (centeredProject L x) (centeredLaw L) (singleLaw L) ∧
    ∀ z ∈ centeredCube L, torusDistance L (centeredProject L x z) x = ‖z‖

def TorusVolumeStatement : Prop :=
  ∀ L, (singleLaw L) Set.univ = ENNReal.ofReal (L.val ^ 3)

def BallVolumeStatement : Prop :=
  ∀ (L : Length) (a : ℝ), 0 < a → ∀ x : Torus L,
    (singleLaw L) {y | torusDistance L y x < 3 * a} ≤ ENNReal.ofReal (36 * Real.pi * a ^ 3)

def ShellVolumeStatement : Prop :=
  ∀ (L : Length) (a : ℝ), 0 < a → ∀ x : Torus L,
    (singleLaw L) {y | 2 * a < torusDistance L y x ∧ torusDistance L y x < 3 * a} ≤
      ENNReal.ofReal ((76 * Real.pi / 3) * a ^ 3)

def EuclideanVolumeTransferStatement : Prop :=
  CenteredCubeStatement → BallVolumeStatement ∧ ShellVolumeStatement

/-- P:1676, the complete mass bound and regularity needed by normalization. -/
def OrbitalMassStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    ∀ X : Configuration n L,
      Integrable (fun y => rawOrbital n L a X y ^ 2) (singleLaw L) ∧
      1 - exclusion n L a ≤ orbitalMass n L a X ∧ orbitalMass n L a X ≤ 1

def OrbitalNormalizationStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    ∀ X : Configuration n L,
      Integrable (fun y => orbital n L a X y ^ 2) (singleLaw L) ∧
      (∫ y, orbital n L a X y ^ 2 ∂singleLaw L) = 1 ∧
      ∀ y, 0 ≤ orbital n L a X y ∧
        orbital n L a X y ^ 2 ≤ 1 / (L.val ^ 3 * (1 - exclusion n L a))

def OrbitalClearanceStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    (∀ X y, (∃ i, torusDistance L y (X i) ≤ 2 * a) → orbital n L a X y = 0) ∧
    (∀ (σ : Equiv.Perm (Fin n)) X y,
      orbital n L a (fun i => X (σ i)) y = orbital n L a X y)

/-- P:1679: a point of the complement of the 3a balls gives a larger configuration. -/
def InsertionDomainStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    (torusAllowed n L a).Nonempty → (torusAllowed (n + 1) L a).Nonempty

def OrbitalGeometryAssemblyStatement : Prop :=
  TorusVolumeStatement → BallVolumeStatement →
    OrbitalMassStatement ∧ OrbitalNormalizationStatement ∧ OrbitalClearanceStatement ∧
      InsertionDomainStatement

def OrbitalMassAssemblyStatement : Prop :=
  TorusVolumeStatement → BallVolumeStatement → OrbitalMassStatement

def OrbitalNormalizationAssemblyStatement : Prop :=
  OrbitalMassStatement → OrbitalNormalizationStatement

def InsertionDomainAssemblyStatement : Prop :=
  TorusVolumeStatement → BallVolumeStatement → InsertionDomainStatement

theorem orbital_geometry (hmass : OrbitalMassAssemblyStatement)
    (hnorm : OrbitalNormalizationAssemblyStatement) (hclear : OrbitalClearanceStatement)
    (hdomain : InsertionDomainAssemblyStatement) : OrbitalGeometryAssemblyStatement := by
  intro hvolume hball
  have hm := hmass hvolume hball
  exact ⟨hm, hnorm hm, hclear, hdomain hvolume hball⟩

end SFLean.Full.Normal

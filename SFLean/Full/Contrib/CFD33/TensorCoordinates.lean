module

public import SFLean.Full.Contrib.CFD.Localization
public import SFLean.W.CFD33.Register
public import SFLean.W.THW071.ColorSectorIsometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.Contrib.CFD33
open Thermal.Energy Thermal.Spatial

/-- Coordinate maps only, including padding for the one-dimensional vacuum. -/
structure TensorCoordinates (g : Geometry) (J : ℕ) (j : Fin (J+1)) where
  joint : Scalar g J →ₗᵢ[ℂ] Entropy.Hilbert (ℕ × ℕ)
  inside : Scalar g j.val →ₗᵢ[ℂ] Entropy.Hilbert ℕ
  outside : Scalar g (J-j.val) →ₗᵢ[ℂ] Entropy.Hilbert ℕ

def nativeConditional {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (w : Fin (J+1) → ℝ) (j : Fin (J+1)) :
    Scalar g J →L[ℂ] Scalar g J :=
  W.CFD33.conditionalOperator (W.THW071.colorSectorMap hm) (W.THX002.stateOperator σ) w j

def jointOperator {g : Geometry} {J : ℕ} {j : Fin (J+1)}
    (d : TensorCoordinates g J j) (Q : Scalar g J →L[ℂ] Scalar g J) :
    Entropy.Operator (ℕ × ℕ) := Entropy.isometricImage d.joint Q

def insideOperator {g : Geometry} {J : ℕ} {j : Fin (J+1)}
    (d : TensorCoordinates g J j) (l : LocalizationData g J) : Entropy.Operator ℕ :=
  Entropy.isometricImage d.inside (W.THX002.stateOperator (l.inside j))

def outsideOperator {g : Geometry} {J : ℕ} {j : Fin (J+1)}
    (d : TensorCoordinates g J j) (l : LocalizationData g J) : Entropy.Operator ℕ :=
  Entropy.isometricImage d.outside (W.THX002.stateOperator (l.outside j))

/-- Split the actual masked block into configuration factors and identify both traces.
This is an operator dictionary; it contains no entropy assertion. -/
def ColorTensorMarginalsStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) (l : LocalizationData p.geometry J)
      (hm : masksValid p.geometry O m),
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
    ∀ j, 0 < l.weight j → ∃ d : TensorCoordinates p.geometry J j,
      Entropy.Marginal (Equiv.refl _)
        (jointOperator d (nativeConditional hm σ l.weight j)) (insideOperator d l) ∧
      Entropy.Marginal (Equiv.prodComm ℕ ℕ)
        (jointOperator d (nativeConditional hm σ l.weight j)) (outsideOperator d l)

end SFLean.Full.Contrib.CFD33

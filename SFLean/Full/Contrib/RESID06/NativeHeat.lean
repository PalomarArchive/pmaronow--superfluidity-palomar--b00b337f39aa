module

public import SFLean.Full.Contrib.AFD08.HeatAction
public import SFLean.W.THW018.ScalarCore
public import SFLean.Full.Thermal.Sandwich.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID06
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

def nativeCarrier (q : SUPT.Job) (J : ℕ) : Submodule ℂ (Scalar (energy q).geometry J) :=
  W.THW018.carrierSubmodule (energy q).geometry (radius (energy q)) J true

/-- Each spectral basis vector is the scalar coordinate of a native weak eigenjet. -/
def NativeEigenbasis (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    [CompleteSpace (nativeCarrier q J)]
    (K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ) : Prop :=
  ∀ k, ∃ u : Jet (energy q).geometry J,
    weakEigenvector (energy q).geometry (radius (energy q)) J (fieldOnCell W)
      (K.energy k) u ∧ u.1 = (K.basis k).val

/-- The native FK pairing dictionary for arbitrary carrier vectors and ambient
tests. The spectral realization is supplied as data. -/
def NativeFieldHeatPairingStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ q.N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
    letI : IsClosed (nativeCarrier q J : Set (Scalar (energy q).geometry J)) :=
      Submodule.isClosed_topologicalClosure _
    letI : CompleteSpace (nativeCarrier q J) := inferInstance
    ∀ K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ,
      Thermal.Sandwich.HeatRegular K → NativeEigenbasis q J W K →
      ∀ (f : nativeCarrier q J) (g : Scalar (energy q).geometry J),
        (∫ XY : Config J × Config J,
          star (g XY.1) * ((halfWeight q J W XY.1 XY.2).toReal : ℂ) * f.val XY.2
          ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J)) =
        inner ℂ g (Thermal.Sandwich.heat K (1 / (2 * q.T.val)) f).val

end SFLean.Full.Contrib.RESID06

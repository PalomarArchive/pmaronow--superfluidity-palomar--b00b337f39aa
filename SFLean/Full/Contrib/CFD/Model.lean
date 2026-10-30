module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.Full.Contrib.SUPC.Residuals
public import SFLean.Full.Contrib.SUPC.BulkScaling

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

def pointEquiv : Point ≃ᵐ Defs.Paths.R3 := MeasurableEquiv.toLp 2 Point

def energy (q : SUPC.Job) : Parameters :=
  ⟨.container (pointEquiv ⁻¹' SUPC.region q), q.N, q.alpha, q.T.val⟩

def slabGeometry : Geometry → Thermal.Slab.Geometry
  | .torus L => .torus L
  | .container U => .container (pointEquiv.symm ⁻¹' U)

/-- The time entry is unused by all equilibrium kernels and laws below. -/
def physical (p : Parameters) : Thermal.Slab.Parameters :=
  ⟨slabGeometry p.geometry, p.N, p.alpha, p.T, 1⟩

def configEquiv (J : ℕ) : Config J ≃ᵐ Defs.Paths.Start J := AFD.configEquiv J

def fieldOnCell (W : Defs.Paths.R3 → ℝ) : Point → ℝ := AFD.fieldOnCell W

def loopWeight (p : Parameters) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X : Defs.Paths.Start J) : ℝ≥0∞ :=
  (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    Thermal.Slab.fieldKernel (physical p).geometry J
      (Thermal.Slab.radius (physical p)) (Thermal.Slab.beta (physical p)) W
      X (fun i => X (π i))

def halfWeight (p : Parameters) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) : ℝ≥0∞ :=
  (J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    Thermal.Slab.fieldKernel (physical p).geometry J
      (Thermal.Slab.radius (physical p)) (Thermal.Slab.beta (physical p)/2) W
      (configEquiv J X) (fun i => configEquiv J Y (π i))

def rowRepresents (p : Parameters) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (R : Config J → Scalar p.geometry J) : Prop :=
  ∀ᵐ X ∂configLaw p.geometry J, ∀ᵐ Y ∂configLaw p.geometry J,
    halfWeight p J W X Y ≠ ⊤ ∧ R X Y = ((halfWeight p J W X Y).toReal : ℂ)

def rowsAt (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ J, 0 < J → J ≤ p.N → nonzeroSector p.geometry (radius p) J →
    ∀ W, Thermal.Slab.boundedField (physical p).geometry W →
    ∃ R : Config J → Scalar p.geometry J, rowRepresents p J W R ∧
      ∀ᵐ X ∂configLaw p.geometry J,
        R X ∈ scalarCarrier p.geometry (radius p) J true ∧
        ∀ k, inner ℂ (R X) (d.eigenjet J (fieldOnCell W) k).1 =
          (Real.exp (-(spectralLevel p.geometry (radius p) J
            (fieldOnCell W) k).toReal/(2*p.T)) : ℂ) *
              (d.eigenjet J (fieldOnCell W) k).1 X

def convolutionAt (p : Parameters) : Prop :=
  ∀ J, 0 < J → J ≤ p.N →
    ∀ W, Thermal.Slab.boundedField (physical p).geometry W →
    ∀ R : Config J → Scalar p.geometry J, rowRepresents p J W R →
      ∀ᵐ X ∂configLaw p.geometry J,
        loopWeight p J W (configEquiv J X) = ENNReal.ofReal (‖R X‖^2)

end SFLean.Full.Contrib.CFD

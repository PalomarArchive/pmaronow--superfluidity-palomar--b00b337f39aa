module

public import SFLean.Full.Contrib.AFD.Localization

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD25
open SFLean.Full.Thermal.Energy

def gramKernel {n : ℕ} (v : ℕ → Config n → ℂ) (X Y : Config n) : ℂ :=
  ∑' k, v k X * star (v k Y)

/-- A coordinate trace expressed by a square summable family of retained vectors. -/
def CoordinateGramExpansionStatement : Prop :=
  ∀ (g : Geometry) (J a b : ℕ) (F : Config a × Config b → Config J),
    MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J) →
    ∀ (v : ℕ → Config J → ℂ) (hv : ∀ k, MemLp (v k) 2 (configLaw g J)),
      HasSum (fun k => ‖(hv k).toLp (v k)‖ ^ 2) 1 →
      ∃ w : ℕ → Scalar g a, HasSum (fun k => ‖w k‖ ^ 2) 1 ∧
        ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
          Integrable (fun Z => gramKernel v (F (X, Z)) (F (Y, Z))) (configLaw g b) ∧
          gramKernel (fun k => w k) X Y =
            ∫ Z, gramKernel v (F (X, Z)) (F (Y, Z)) ∂configLaw g b

/-- Two normalized Gram families with equal operator coefficients have equal kernels. -/
def GramKernelSeparationStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (v w : ℕ → Scalar g j),
    HasSum (fun k => ‖v k‖ ^ 2) 1 → HasSum (fun k => ‖w k‖ ^ 2) 1 →
    (∀ u z : Scalar g j,
      (∑' k, inner ℂ u (v k) * inner ℂ (v k) z) =
        ∑' k, inner ℂ u (w k) * inner ℂ (w k) z) →
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      gramKernel (fun k => v k) X Y = gramKernel (fun k => w k) X Y

end SFLean.Full.Contrib.AFD25

module

public import SFLean.Full.Contrib.RESID219.CoreCoordinates
public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219

/-- Literal ordered tensor products, retaining the final label at each step. -/
def productScalar {g : Geometry} (e : ℕ → Scalar g 1) :
    (n : ℕ) → ProductIndex (n + 1) → Scalar g (n + 1)
  | 0, m => e (m 0)
  | n + 1, m => SFLean.Full.W.THW079.tensorConfig g (n + 1) 1
      (e (m (Fin.last (n + 1)))) (productScalar e n (Fin.init m))

/-- Tensor products of jets, with the literal product-rule gradients. -/
def productJet {g : Geometry} (v : ℕ → Jet g 1) :
    (n : ℕ) → ProductIndex (n + 1) → Jet g (n + 1)
  | 0, m => v (m 0)
  | n + 1, m => SFLean.Full.W.THW079.tensorJet g (n + 1) 1
      (productJet v n (Fin.init m)) (v (m (Fin.last (n + 1))))

/-- Density of the ordered tensor family on supported container vectors. -/
def SupportedTensorTotalStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ e : ℕ → Scalar (.container U) 1,
      Orthonormal ℂ e →
      closure (Submodule.span ℂ (range e) : Set (Scalar (.container U) 1)) =
        scalarCarrier (.container U) (-1) 1 true →
      ∀ n : ℕ, ∀ u ∈ smoothCore (.container U) (-1) (n + 1) univ false,
        u.1 ∈ closure (Submodule.span ℂ (range (productScalar e n)) :
          Set (Scalar (.container U) (n + 1)))

/-- Product-rule jets belong to the labelled free Dirichlet form and have
the additive weak eigenvalue. This statement contains no coordinate map. -/
def TensorWeakActionStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet (.container U) 1),
      (∀ k, weakEigenvector (.container U) (-1) 1 (fun _ => 0) (a k) (v k)) →
      ∀ (n : ℕ) (m : ProductIndex (n + 1)),
        productJet v n m ∈ formDomain (.container U) (-1) (n + 1) univ false ∧
        ∀ u ∈ formDomain (.container U) (-1) (n + 1) univ false,
          formPair (fun _ => 0) u (productJet v n m) =
            (productEnergy a m : ℂ) * inner ℂ u.1 (productJet v n m).1

/-- Only the weak tensor identity against literal compact smooth tests.
Form-domain membership, extension to the closed domain, and the finite
quadratic estimates are separate proved steps. -/
def CoreTensorTestingStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet (.container U) 1),
      (∀ k, weakEigenvector (.container U) (-1) 1 (fun _ => 0) (a k) (v k)) →
      ∀ (n : ℕ) (m : ProductIndex (n + 1)),
        ∀ u ∈ smoothCore (.container U) (-1) (n + 1) univ false,
          formPair (fun _ => 0) u (productJet v n m) =
            (productEnergy a m : ℂ) * inner ℂ u.1 (productJet v n m).1

end SFLean.Full.Contrib.RESID323

module

public import SFLean.Full.Contrib.UFK12S.BridgeModel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.UFK12S
open BHYP Defs.Paths

/-- The literal kernel integral is an L2 vector in the closed scalar carrier. -/
def EuclideanFieldActionCarrierStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ (G : Set (Euclidean ι)), IsOpen G → HFKA.euclideanZeroEnergy ι κ G →
    ∀ (V : Euclidean ι → ℝ), Measurable V →
    ∀ (M : ℝ), 0 ≤ M → (∀ x, |V x| ≤ M) →
    ∀ (t : Duration) (f : Operators.physicalSpace (euclideanFormDomain ι G)),
      (∀ x, Integrable (fun y => euclideanKernel ι κ G V t x y *
        (f : EuclideanL2 ι) y) (euclideanLaw ι)) ∧
      ∃ hf : MemLp (fun x => ∫ y, euclideanKernel ι κ G V t x y *
        (f : EuclideanL2 ι) y ∂euclideanLaw ι) 2 (euclideanLaw ι),
        hf.toLp _ ∈ Operators.physicalSpace (euclideanFormDomain ι G)

/-- Absolute integrability needed for exchanging the intermediate endpoint and
the final endpoint in two successive kernel actions. -/
def EuclideanFieldFubiniStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ (G : Set (Euclidean ι)), IsOpen G → HFKA.euclideanZeroEnergy ι κ G →
    ∀ (V : Euclidean ι → ℝ), Measurable V →
    ∀ (M : ℝ), 0 ≤ M → (∀ x, |V x| ≤ M) →
    ∀ (s t : Duration) (f : Operators.physicalSpace (euclideanFormDomain ι G))
      (x : Euclidean ι),
      Integrable (fun q : Euclidean ι × Euclidean ι =>
        euclideanKernel ι κ G V s x q.1 *
          (euclideanKernel ι κ G V t q.1 q.2 * (f : EuclideanL2 ι) q.2))
        ((euclideanLaw ι).prod (euclideanLaw ι))

end SFLean.Full.Contrib.UFK12S

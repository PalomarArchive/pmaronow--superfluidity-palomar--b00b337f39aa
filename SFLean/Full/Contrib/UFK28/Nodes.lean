module

public import SFLean.Full.Contrib.UFK.ZeroIdentification
public import SFLean.W.HFKA06.PeriodicCore
public import SFLean.W.HFKA06.PeriodicHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK28

open SFLean.Full.Contrib.BHYP
open SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.HFKA05
open SFLean.Full.Operators
open SFLean.Full.W.HFKA06

/-- The compact smooth periodic tests have the asserted weak generator limit
against every vector in the weighted closed form core. -/
def PeriodicSmoothWeakGeneratorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)), IsOpen G →
    ∀ (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G)),
    KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) P →
    HeatEvolutionStatement P 0 →
    ∀ v : weightedCore ι L κ G,
      (∃ w ∈ periodicSmoothJets ι L G,
        (v : FormJet (PeriodicL2 ι L) ι) =
          jetScale (fun i => Real.sqrt (κ i)) w) →
    ∀ u : weightedCore ι L κ G,
      Tendsto (fun n : ℕ =>
        inner ℂ (((bufferTime n)⁻¹ : ℂ) •
          (formEmbedding ι L κ G v - P (bufferTime n)
            (formEmbedding ι L κ G v)))
          (formEmbedding ι L κ G u)) atTop
        (𝓝 (inner ℂ v u - inner ℂ (formEmbedding ι L κ G v)
          (formEmbedding ι L κ G u)))

end SFLean.Full.Contrib.UFK28

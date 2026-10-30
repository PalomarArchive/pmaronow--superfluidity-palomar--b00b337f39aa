module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves
public import SFLean.W.HFKA05.Constant

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

theorem composition_of_kernelEnergy {X : Type} [MeasurableSpace X]
    (μ : Measure X) {ι : Type} [Fintype ι]
    (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (q : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (K : Duration → X → X → ℂ) (M : ℝ)
    (henergy : KernelEnergyStatement μ D q K M)
    (P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement μ D K P)
    (hnegative : ∀ t, t ≤ 0 → P t = 1) :
    ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t) := by
  obtain ⟨Q, hQ, hQ0, hQcomp, _⟩ := henergy
  have he (t : ℝ) (ht : 0 ≤ t) : P t = Q t := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · exact (hnegative 0 le_rfl).trans hQ0.symm
    · exact HFKA05.kernelPairing_unique μ D hpair hQ t ht
  intro s t hs ht
  rw [he (s+t) (add_nonneg hs ht), he s hs, he t ht]
  exact hQcomp s t hs ht

theorem euclideanFieldComposition_constant {ι : Type} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι))
    (hzero : SFLean.Full.Contrib.HFKA.euclideanZeroEnergy ι κ G) (c : ℝ)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement (euclideanLaw ι)
      (euclideanFormDomain ι G) (euclideanKernel ι κ G (fun _ => c)) P)
    (hnegative : ∀ t, t ≤ 0 → P t = 1) :
    ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t) :=
  composition_of_kernelEnergy (euclideanLaw ι) (euclideanFormDomain ι G)
    (scalarForm (euclideanLaw ι) κ (fun _ => c))
    (euclideanKernel ι κ G (fun _ => c)) |c|
    (HFKA05.euclideanPotentialPerturbation_constant ι κ G hzero c |c| le_rfl)
    P hpair hnegative

end SFLean.Full.W.UFK12S

module

public import SFLean.Full.Contrib.UFK17.PeriodicFieldPairing

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK17

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.UFK17

theorem PeriodicFieldPairingStatement_of_kernelForm
    (hform : PeriodicFieldKernelFormStatement) :
    PeriodicFieldPairingStatement := by
  intro ι hι hιdec L κ hκ G hG hzero V hV M hM hbound
  classical
  have hex : ∀ t (ht : 0 < t),
      ∃ B : Operators.physicalSpace (periodicFormDomain ι L G) →L⋆[ℂ]
          Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] ℂ,
        (∀ f g : Operators.physicalSpace (periodicFormDomain ι L G),
          Integrable
            (kernelPair (periodicLaw ι L)
              (periodicKernel ι L κ G V ⟨t, ht⟩) f g)
            ((periodicLaw ι L).prod (periodicLaw ι L))) ∧
        (∀ f g : Operators.physicalSpace (periodicFormDomain ι L G),
          B f g = star (∫ z,
            kernelPair (periodicLaw ι L)
              (periodicKernel ι L κ G V ⟨t, ht⟩) f g z
            ∂(periodicLaw ι L).prod (periodicLaw ι L))) :=
    hform ι L κ hκ G hG V hV M hM hbound
  choose B hB using hex
  let P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G) :=
    fun t => if ht : 0 < t then
      InnerProductSpace.continuousLinearMapOfBilin (B t ht) else 1
  refine ⟨P, ?_, ?_⟩
  · intro t ht f g
    have hPt : P t = InnerProductSpace.continuousLinearMapOfBilin (B t ht) := by
      simp [P, ht]
    refine ⟨(hB t ht).1 f g, ?_⟩
    rw [hPt]
    calc
      inner ℂ g (InnerProductSpace.continuousLinearMapOfBilin (B t ht) f) =
          star (inner ℂ (InnerProductSpace.continuousLinearMapOfBilin (B t ht) f) g) := by
            exact (inner_conj_symm (𝕜 := ℂ) g _).symm
      _ = star (B t ht f g) := by
        rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
      _ = ∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G V ⟨t, ht⟩) f g z
          ∂(periodicLaw ι L).prod (periodicLaw ι L) := by
        rw [(hB t ht).2 f g]
        simp
  · intro t ht
    have hn : ¬ 0 < t := not_lt_of_ge ht
    simp [P, hn]

end SFLean.Full.W.UFK17

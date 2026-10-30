module

public import SFLean.Full.Contrib.UFK.EuclideanZeroLeaves
public import SFLean.W.UFK01S.KernelL2
public import SFLean.W.UFK01S.KernelOperator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK01S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK

/-- Compress the literal kernel's bounded integral operator to the closed
physical subspace, and extend it by the identity at nonpositive times. -/
theorem EuclideanZeroPairingStatement_holds : EuclideanZeroPairingStatement := by
  intro ι instι decι G hG hb
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let S := Operators.physicalSpace (euclideanFormDomain ι G)
  let A (t : Defs.Paths.Duration) : S →L[ℂ] S :=
    S.subtypeL.adjoint.comp
      ((kernelOperator (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t)
        (zeroKernel_memLp ι G hG hb t)).comp S.subtypeL)
  let P : ℝ → S →L[ℂ] S := fun t => if ht : 0 < t then A ⟨t, ht⟩ else 1
  refine ⟨P, ?_, ?_⟩
  · intro t ht f g
    refine ⟨?_, ?_⟩
    · exact (SDX025.kernel_triple_integrable (zeroKernel_memLp ι G hG hb ⟨t, ht⟩)
        (f : EuclideanL2 ι) (g : EuclideanL2 ι)).congr
          (Filter.Eventually.of_forall fun z => by simp [kernelPair])
    · change inner ℂ g (P t f) = _
      simp only [P, dite_eq_left ht, A, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      exact kernelOperator_pairing
        (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩)
        (zeroKernel_memLp ι G hG hb ⟨t, ht⟩) (f : EuclideanL2 ι) (g : EuclideanL2 ι)
  · intro t ht
    have hp : ¬0 < t := not_lt.mpr ht
    simp only [P, dite_eq_right hp]

end SFLean.Full.W.UFK01S

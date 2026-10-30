module

public import SFLean.W.F2LTO020.Acceptance
public import SFLean.W.F2LTO020.GainIntegration

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def physicalAccepted {p : SlabParams} (A : SurgeryAdapter p)
    (h : Measurable A.stateEquiv) : Kernel (Marked p) (Marked p) :=
  ((model A).averageAccepted.comap A.stateEquiv h).map A.stateEquiv.symm

theorem liftedQ_eq_completion {p : SlabParams} (A : SurgeryAdapter p)
    (h : Measurable A.stateEquiv) (hi : Measurable A.stateEquiv.symm) :
    liftedQ A = SFLean.Variance.completion (physicalAccepted A h) := by
  rw [liftedQ, dif_pos h]
  exact conjugate_completion A.stateEquiv h hi (model A).averageAccepted

theorem physical_accepted_mass (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) :
    (∫⁻ z, physicalAccepted A h.1 z univ ∂markedSlab p) =
      ∫⁻ x, (model A).averageAccepted x univ ∂(model A).μ := by
  have he := h.1
  have hi := h.2.1
  have hμ : (model A).μ = (markedSlab p).map A.stateEquiv := h.2.2.2.2.2.2.2.2.2.2.2.1
  calc
    _ = ∫⁻ z, (model A).averageAccepted (A.stateEquiv z) univ ∂markedSlab p := by
      apply lintegral_congr
      intro z
      simp only [physicalAccepted, Kernel.map_apply _ hi,
        Measure.map_apply hi MeasurableSet.univ, preimage_univ, Kernel.comap_apply]
      rfl
    _ = ∫⁻ x, (model A).averageAccepted x univ ∂(markedSlab p).map A.stateEquiv :=
      (lintegral_map ((model A).averageAccepted.measurable_coe MeasurableSet.univ) he).symm
    _ = _ := congrArg (fun ν => ∫⁻ x, (model A).averageAccepted x univ ∂ν) hμ.symm

theorem winding_gain_of_accepted_increment
    (hprob : SlabProbabilityStatement) (c : Choices) (hc : PreparedV2 c)
    (p : SlabParams) (hp : ScaledInput c p) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) (hmove : MoveEstimates c p (liftedQ A))
    (hpart : SFLean.SkeletonB.SurgeryPart2Holds (model A)
      (surgeryRC c.toRouteChoice) (groupBase c.toGroupChoice))
    (hmem : MemLp (phi p) 2 (markedSlab p))
    (hinc : ∀ᵐ z ∂(markedSlab p) ⊗ₘ physicalAccepted A h.1,
      (1 : ℝ) ≤ phi p z.2 - phi p z.1) :
    Integrable (phi p) (markedSlab p) ∧
      Integrable (phi p) ((markedSlab p).bind (liftedQ A)) ∧
      1 / 2 ≤ SFLean.Variance.meanGain (markedSlab p) (liftedQ A) (phi p) := by
  haveI : IsProbabilityMeasure (markedSlab p) := (hprob p hp.1).2.1
  have hQ := liftedQ_eq_completion A h.1 h.2.1
  haveI : IsMarkovKernel (SFLean.Variance.completion (physicalAccepted A h.1)) := by
    rw [← hQ]
    exact hmove.1
  have hq := subprob_of_markov_completion (physicalAccepted A h.1)
  have hacc : ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ z, physicalAccepted A h.1 z univ ∂markedSlab p := by
    rw [physical_accepted_mass c p A h]
    exact average_accepted_floor c hc p A hpart
  have hchi : SFLean.Variance.chiSq ((markedSlab p).bind (liftedQ A)) (markedSlab p) < ⊤ :=
    hmove.2.2.2.trans_lt ENNReal.ofReal_lt_top
  rw [hQ] at hchi ⊢
  exact completed_gain_lower_bound (markedSlab p) (physicalAccepted A h.1) hq
    (by rw [← hQ]; exact hmove.2.2.1) hchi (phi p) hmem hinc (1 / 2) (by norm_num) hacc

end SFLean.Full.W.F2LTO020

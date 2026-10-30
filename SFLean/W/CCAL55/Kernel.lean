module

public import SFLean.W.CCAL55.Endpoint
public import SFLean.W.CC01.CDT.KernelLaws

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL55
open SFLean.Full.Contrib.CCAL55
open SFLean.Full.Defs.Paths

theorem boseKernelMass_eq_fixed (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (β : Duration) (X Y : Start N) :
    boseKernelMass N L a U β X Y =
      SFLean.Full.Fix2.OP.containerKernelMass N (dilatedContainer U L) a β
        (SFLean.Full.W.F2OP008.assembleConfiguration X)
        (SFLean.Full.W.F2OP008.assembleConfiguration Y) := by
  unfold boseKernelMass SFLean.Full.Fix2.OP.containerKernelMass
  simp only [SFLean.Full.W.F2OP008.configurationStart_assemble]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  simp only [containerSurvives, containerAllowed, dilatedContainer,
    SFLean.Full.Fix2.OP.unitLength, one_smul, image_id']

theorem boseKernelMass_diagonal_half_square (N : ℕ) (L : Length) (a : ℝ) (U : Set R3)
    (hU : IsOpen U) (hR : IsOpen (dilatedContainer U L)) (β : Duration) (X : Start N) :
    boseKernelMass N L a U β X X =
      ∫⁻ Y, boseKernelMass N L a U (halfDuration β) X Y ^ 2
        ∂configurationLebesgue N := by
  have hm : Measurable (fun Y => boseKernelMass N L a U (halfDuration β) X Y ^ 2) :=
    ((boseKernelMass_measurable N L a U hU (halfDuration β)).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  rw [boseKernelMass_eq_fixed,
    SFLean.Full.W.CC01.CDT.diagonal_eq_half_square N (dilatedContainer U L) a hR β]
  calc
    _ = ∫⁻ Y, boseKernelMass N L a U (halfDuration β) X
        (SFLean.Full.Fix2.OP.configurationStart Y) ^ 2 ∂SFLean.Full.Operators.ambientLaw N := by
      apply lintegral_congr
      intro Y
      rw [boseKernelMass_eq_fixed, SFLean.Full.W.F2OP008.assemble_configurationStart]
    _ = _ := (SFLean.Full.W.F2OP008.configurationStart_measurePreserving N).lintegral_comp hm

end SFLean.Full.W.CCAL55

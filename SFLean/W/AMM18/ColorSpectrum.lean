module

public import SFLean.W.AMM18.EnergySpaces
public import SFLean.Full.Contrib.AMM18.Projection
public import SFLean.W.AMM18.NativeProjection

@[expose] public section

noncomputable section
set_option autoImplicit false
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.AMM18

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem inclusion_projection_symmetric (i : H →ₗᵢ[ℂ] F) :
    (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).IsSymmetric := by
  intro f g
  change inner ℂ (i (i.toContinuousLinearMap.adjoint f)) g =
    inner ℂ f (i (i.toContinuousLinearMap.adjoint g))
  exact (i.toContinuousLinearMap.adjoint_inner_right _ _).symm.trans
    (i.toContinuousLinearMap.adjoint_inner_left _ _)

theorem inclusion_projection_idempotent (i : H →ₗᵢ[ℂ] F) :
    (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) *
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
        i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint := by
  ext f
  change i (i.toContinuousLinearMap.adjoint
    (i (i.toContinuousLinearMap.adjoint f))) = i (i.toContinuousLinearMap.adjoint f)
  congr 1
  exact congrArg (fun T : H →L[ℂ] H => T (i.toContinuousLinearMap.adjoint f))
    i.adjoint_comp_self

theorem ColorSpectrumStatement_of_residuals
    (hdomain : Contrib.AMM18.ColorProjectionDomainStatement)
    (hpair : Contrib.AMM18.ColorProjectionPairStatement) :
    Contrib.AMM.ColorSpectrumStatement := by
  intro a ha D hD
  have hL := SDX035.finiteSumHamiltonian_heatRegular D.K hD.1
  have hP : FormProjectionCommutation (SDX035.finiteSumHamiltonian D.K)
      (Contrib.AMM18.colorProjection a) :=
    ⟨inclusion_projection_symmetric (Contrib.AMM.colorInclusion a),
      inclusion_projection_idempotent (Contrib.AMM.colorInclusion a),
      hdomain a ha D hD, hpair a ha D hD⟩
  obtain ⟨J, hJ, K, hK, hR⟩ := reducing_spectrum
    (SDX035.finiteSumHamiltonian D.K) (Contrib.AMM.colorInclusion a) hL hP
  exact ⟨J, hJ, K, hK, hR, hP⟩

theorem ColorSpectrumStatement_holds : Contrib.AMM.ColorSpectrumStatement :=
  ColorSpectrumStatement_of_residuals
    ColorProjectionDomainStatement_holds ColorProjectionPairStatement_holds

end SFLean.Full.W.AMM18

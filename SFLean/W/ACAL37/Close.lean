module

public import SFLean.W.ACAL37.Companion

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ACAL37

open SFLean.Full.Contrib.ACAL37

theorem TiltStatesStatement_of_residuals
    (hcov : CovarianceKernelStatement) (hsections : HalfKernelSectionsStatement) :
    SFLean.Full.Contrib.ACAL.TiltStatesStatement := by
  intro hmul p d hp hd _hhalf G hG
  obtain ⟨σ, hσ, ht⟩ := tilted_state_of_covariance_kernel hcov hmul p d hp hd G hG
  obtain ⟨τ, hτ, hc⟩ := companion_state_of_kernel_nodes hcov hsections p d hd G hG
  obtain ⟨hi, hpos⟩ := tilt_moment_integrable_pos p d hd G hG
  exact ⟨hi, hpos, σ, τ, hσ, hτ, ht, hc⟩

end SFLean.Full.W.ACAL37

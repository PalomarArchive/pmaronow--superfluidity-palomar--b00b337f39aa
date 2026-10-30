module

public import SFLean.W.ACAL39.Entropy
public import SFLean.W.ACAL39.TiltOperator
public import SFLean.Full.Contrib.ACAL39.CompanionPairing

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.ACAL39

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem normalizedTilt_adjoint {p : Parameters} {d : ThermalData p.geometry}
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    (B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N) (hB : B.IsPositive) :
    (normalizedTilt (d := d) hG B).adjoint =
      ((Real.sqrt (tiltMoment p d G))⁻¹ : ℂ) • (B ∘L THW076.expOnScalar hG) := by
  simp only [normalizedTilt, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    hB.isSymmetric.clm_adjoint_eq, expOnScalar_adjoint, map_inv₀, Complex.conj_ofReal]

theorem normalizedTilt_left_product {p : Parameters} {d : ThermalData p.geometry}
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    (B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N) (hB : B.IsPositive)
    (hM : 0 < tiltMoment p d G) :
    normalizedTilt (d := d) hG B ∘L (normalizedTilt (d := d) hG B).adjoint =
      ((tiltMoment p d G : ℂ)⁻¹) •
        (THW076.expOnScalar hG ∘L (B ∘L B) ∘L THW076.expOnScalar hG) := by
  have hs : (Real.sqrt (tiltMoment p d G) : ℂ) ^ 2 = (tiltMoment p d G : ℂ) := by
    exact_mod_cast Real.sq_sqrt hM.le
  rw [normalizedTilt_adjoint hG B hB]
  ext v
  simp only [normalizedTilt, smul_apply, ContinuousLinearMap.comp_apply,
    map_smul, smul_smul]
  rw [← mul_inv, ← pow_two, hs]

theorem SquareRootSpectrumStatement_of_companionPairing
    (hcomp : SFLean.Full.Contrib.ACAL39.CompanionPairingStatement) :
    SFLean.Full.Contrib.ACAL.SquareRootSpectrumStatement := by
  intro p d _hp hd hhalf G hG σ τ hσ _hkσ hfσ hτ _hkτ hfτ ht hc
  obtain ⟨A, B, hB, hBB, hA, hK⟩ := hhalf
  have hγ := gibbs_spectral hd
  have hM := tiltMoment_pos hd hG
  have hAs : A = THX002.stateOperator (gibbs p d p.N (fun _ => 0)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [hA, THX002.stateOperator_pair hγ]
  have hs : THX002.stateOperator σ =
      normalizedTilt (d := d) hG B ∘L (normalizedTilt (d := d) hG B).adjoint := by
    rw [normalizedTilt_left_product hG B hB hM, hBB, hAs]
    exact tilt_stateOperator hG (spectral_of_valid hσ) hγ ht
  have htau : THX002.stateOperator τ =
      (normalizedTilt (d := d) hG B).adjoint ∘L normalizedTilt (d := d) hG B := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [THX002.stateOperator_pair (spectral_of_valid hτ),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      normalizedTilt_pair hG B hM]
    exact hcomp p d hγ B hB (hBB.trans hAs) hK G hG hM τ (spectral_of_valid hτ) hc u v
  exact entropy_eq_of_adjoint_products (spectral_of_valid hσ) (spectral_of_valid hτ)
    hfσ hfτ _ hs htau

end SFLean.Full.W.ACAL39

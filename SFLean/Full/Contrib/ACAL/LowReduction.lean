module

public import SFLean.Full.Contrib.ACAL.Close
public import SFLean.W.ACAL.Energy
public import SFLean.W.ACAL.Numerics

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem diagonalTilt_of_leaves (hhalf : HalfKernelStatement)
    (hconstruct : TiltConstructionStatement) (hspectrum : SquareRootSpectrumStatement)
    (henergy : ∀ p d, SFLean.Full.Fix2.THM1.TiltEnergyStatementV2 p d) (hsimple : SimpleMixtureStatement)
    (happrox : ∀ p d, SFLean.Full.Fix2.THM1.SimpleApproximationStatementV2 p d)
    (hdpi : SUPT.MixtureDPIStatement)
    (p : Parameters) (d : ThermalData p.geometry) (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hw : SFLean.Full.Fix2.THM1.WeightedMinmaxHeatStatementV2 p) : DiagonalTiltStatement p d :=
  SFLean.Full.Fix2.THM1.diagonalTilt_assembly_v2 p d hp hd (hhalf p d hp hd) hw
    (hconstruct p d) (hspectrum p d) (henergy p d) (happrox p d (hsimple hdpi p d))

theorem coefficient_small {p : Parameters} {c C : ℝ} (ha : 0 ≤ p.alpha) (h : c ≤ C)
    (hsmall : C*p.alpha^3/(density p)^2 ≤ 1/4) :
    c*p.alpha^3/(density p)^2 ≤ 1/4 := by
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (pow_nonneg ha 3)) (sq_nonneg _)).trans hsmall

/-- Uniform profile and shortage moment, before any spatial threshold tuple is supplied. -/
theorem lowMoments_of_leaves
    (hprofiles : SFLean.Full.Fix2.THM1.LowProfileConstructionStatementV2)
    (hfill : SFLean.Full.Fix2.THM1.FillingVectorStatementV2)
    (hisometry : ∀ p A k psi, FillingIsometryStatement p A k psi)
    (hshort : (∀ p, parametersValid p → SFLean.Full.Thermal.Spatial.TwoColorStatement p) →
      KineticEntropyStatement → ∀ Cinc Cfill, ShortagePenaltyStatementV3 Cinc Cfill)
    (hcolor : ∀ p, parametersValid p → SFLean.Full.Thermal.Spatial.TwoColorStatement p)
    (hke : KineticEntropyStatement)
    (hdiff : ∀ p d, SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
      ∀ A phi apenalty B a Cphi,
      SFLean.Full.Fix2.THM1.ShortageDifferentialStatementV2 p d A phi apenalty B a Cphi)
    (Cinc : ℝ) (hinc : 0 < Cinc) :
    ∃ alphaMin a Ccut D0 : ℝ, 2 ≤ alphaMin ∧ 0 < a ∧ 0 < Ccut ∧ 1 < D0 ∧
      ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
        alphaMin ≤ p.alpha → D0 ≤ density p → p.T ≤ 1 → radius p < 1/32 →
        Ccut*p.alpha^3/(density p)^2 ≤ 1/4 →
        EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
        SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
        DiagonalTiltStatement p d →
        ∃ profile : Finset Site → Point → ℝ,
          SFLean.Full.Fix2.THM1.LowProfileSupplyStatementV2 p profile ∧
          ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) a := by
  obtain ⟨Cfill, hCfill, hfill⟩ := hfill
  have hCf : 0 < Cfill := by linarith
  obtain ⟨alphaMin, eta, Csmall, ap, B, D0, halpha, heta, heta1, hsmall, hap, hB, hD0, hpen⟩ :=
    hshort hcolor hke Cinc Cfill hinc hCf
  obtain ⟨chi, Cphi, hchi, hCphi, hprofile⟩ := hprofiles
  obtain ⟨a, ha, _, hrate⟩ := SFLean.Full.W.ACAL.low_rate ap B Cphi hap hB hCphi
  let Ccut := Cfill*eta+Csmall*eta+1
  have hcut : 0 < Ccut := by dsimp [Ccut]; positivity
  refine ⟨alphaMin, a, Ccut, D0, halpha, ha, hcut, hD0, ?_⟩
  intro p d hp halpha' hD hT hr hcut' he hd ht
  have halpha1 : 1 ≤ p.alpha := by linarith
  have hfillSmall : Cfill*eta*p.alpha^3/(density p)^2 ≤ 1/4 := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show Cfill*eta ≤ Ccut by dsimp [Ccut]; nlinarith [mul_pos hsmall heta])
        (pow_nonneg hp.2.2.1.le 3)) (sq_nonneg _)).trans hcut'
  have hpenSmall : Csmall*eta*p.alpha^3/(density p)^2 ≤ 1/4 := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show Csmall*eta ≤ Ccut by dsimp [Ccut]; nlinarith [mul_pos hCf heta])
        (pow_nonneg hp.2.2.1.le 3)) (sq_nonneg _)).trans hcut'
  have hfill' := hfill p eta hp heta heta1 hfillSmall
  have hprob := SFLean.Full.W.ACAL.equilibrium_probability p d hd
  refine ⟨fun A => SFLean.Full.Fix2.THM1.centralProfileV2 p.geometry A chi,
    ⟨chi, Cphi, hchi, hCphi, fun _ => rfl, hprofile p hp.1⟩, ?_⟩
  intro A hA
  obtain ⟨hprof, _⟩ := hprofile p hp.1 A hA
  have hpen' := hpen p hp halpha' hD hT hr hpenSmall he hfill' (hisometry p)
    A _ Cphi hA hprof
  obtain ⟨hi, hderiv⟩ := hdiff p d hd A _ ap B a Cphi hp hprob hA hprof ha hap hB
    (hrate p.alpha p.T halpha1 hT) hpen' ht
  exact SFLean.Full.Fix2.THM1.lowMoment_v2 p d A _ a Cphi hp hprob hA hprof ha hderiv
    SFLean.Full.W.THW060.DifferentialBarrierStatement_holds hi

end SFLean.Full.Contrib.ACAL

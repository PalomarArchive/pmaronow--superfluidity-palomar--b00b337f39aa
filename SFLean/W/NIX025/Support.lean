module

public import SFLean.Full.Normal.TrialNodes
public import SFLean.W.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Geometry.IntegralConfigurationCons

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX025
open SFLean.Full.Operators SFLean.Full.Normal

theorem named_torusLaw_eq (n : ℕ) (L : Length) :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) :=
  SFLean.Full.W.OPW007.torusLaw_eq_donor n L

theorem named_singleLaw_eq (L : Length) :
    singleLaw L = (MeasureSpace.volume : Measure (Torus L)) := by
  simp only [singleLaw, SFLean.Full.W.OPW007.circleLaw_eq_donor]
  rfl

theorem hasWeakGradient_of_ae {n : ℕ} {L : Length}
    {f h : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hfh : f =ᵐ[torusLaw n L] h) (hf : HasWeakGradient n L f g) :
    HasWeakGradient n L h g := by
  refine ⟨hf.1.ae_eq hfh, ?_⟩
  intro τ hτ p
  have he : (fun Z => f Z * torusDerivative n L τ p Z) =ᵐ[torusLaw n L]
      (fun Z => h Z * torusDerivative n L τ p Z) :=
    hfh.mono fun Z hZ => congrArg (fun c => c * torusDerivative n L τ p Z) hZ
  obtain ⟨hi, hj, hh⟩ := hf.2 τ hτ p
  exact ⟨hi.congr he, hj, (integral_congr_ae he).symm.trans hh⟩

theorem asL2_congr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℂ} (hfh : f =ᵐ[μ] h) : asL2 μ f = asL2 μ h := by
  classical
  by_cases hf : MemLp f 2 μ
  · have hh := hf.ae_eq hfh
    simp only [asL2, dif_pos hf, dif_pos hh]
    exact MemLp.toLp_congr hf hh hfh
  · have hh : ¬MemLp h 2 μ := fun hh => hf (hh.ae_eq hfh.symm)
    simp only [asL2, dif_neg hf, dif_neg hh]

theorem functionJet_congr {n : ℕ} {L : Length} {f h : Configuration n L → ℂ}
    (hfh : f =ᵐ[torusLaw n L] h) : functionJet n L f = functionJet n L h := by
  have he : HasWeakGradient n L f = HasWeakGradient n L h := by
    funext g
    exact propext ⟨hasWeakGradient_of_ae hfh, hasWeakGradient_of_ae hfh.symm⟩
  simp only [functionJet, weakGradient, he, asL2_congr hfh]

theorem tail_ae {n : ℕ} {L : Length} {f h : Configuration n L → ℂ}
    (hfh : f =ᵐ[torusLaw n L] h) :
    (fun Z : Configuration (n + 1) L => f (tailConfiguration Z)) =ᵐ[torusLaw (n + 1) L]
      (fun Z => h (tailConfiguration Z)) := by
  rw [named_torusLaw_eq] at hfh ⊢
  exact (OAI.HardSphere.configurationTail_quasiPreserving n L).ae_eq_comp hfh

theorem tail_memLp {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : MemLp f 2 (torusLaw n L)) :
    MemLp (fun Z : Configuration (n + 1) L => f (tailConfiguration Z)) 2
      (torusLaw (n + 1) L) := by
  rw [named_torusLaw_eq] at hf ⊢
  exact OAI.HardSphere.memLp_configurationTail hf

theorem continuous_memLp {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : Continuous f) : MemLp f 2 (torusLaw n L) := by
  rw [named_torusLaw_eq]
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem continuous_memLp_top {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : Continuous f) : MemLp f ∞ (torusLaw n L) :=
  hf.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace f) (torusLaw n L)

theorem integral_cons {n : ℕ} {L : Length} {F : Configuration (n + 1) L → ℝ}
    (hF : Integrable F (torusLaw (n + 1) L)) :
    (∫ Z, F Z ∂torusLaw (n + 1) L) =
      ∫ X, ∫ y, F (insert X y) ∂singleLaw L ∂torusLaw n L := by
  rw [named_torusLaw_eq] at hF
  simp only [named_torusLaw_eq, named_singleLaw_eq]
  exact OAI.HardSphere.integral_configuration_cons F hF

theorem asL2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖asL2 μ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simp only [asL2, dif_pos hf]
  rw [OAI.IndicatorStrong.norm_sq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx =>
    congrArg (fun c : ℂ => ‖c‖ ^ 2) hx)

end SFLean.Full.W.NIX025

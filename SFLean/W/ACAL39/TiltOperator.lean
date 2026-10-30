module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THX002.KernelPair
public import SFLean.W.THW076.Multipliers
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW078.ClassicalApproximation

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.ACAL39

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem spectral_of_valid {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) : spectralStateValid σ :=
  ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem gibbs_spectral {p : Parameters} {d : ThermalData p.geometry}
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d) :
    spectralStateValid (gibbs p d p.N (fun _ => 0)) := by
  have hzero : boundedField (fun _ : Point => (0 : ℝ)) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  exact spectral_of_valid (hd.2.2.1 p.N hd.2.2.2.2 _ hzero).2.1

theorem tiltMoment_pos {p : Parameters} {d : ThermalData p.geometry}
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G) :
    0 < tiltMoment p d G := by
  have hzero : boundedField (fun _ : Point => (0 : ℝ)) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hstate := (hd.2.2.1 p.N hd.2.2.2.2 _ hzero).2.1
  have : IsProbabilityMeasure (equilibriumLaw p d) :=
    THW023.positionLaw_probability _ hstate
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  have hi := (THW078.bounded_tilt_integrable (equilibriumLaw p d) G
    hL.continuous.measurable M hM).1
  exact integral_exp_pos hi

theorem expOnScalar_adjoint {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) :
    (THW076.expOnScalar hG).adjoint = THW076.expOnScalar hG := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, THW076.expOnScalar_inner_right]

theorem tilt_stateOperator {p : Parameters} {d : ThermalData p.geometry}
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    {σ : State p.geometry p.N} (hσ : spectralStateValid σ)
    (hd : spectralStateValid (gibbs p d p.N (fun _ => 0)))
    (ht : tiltRelation p d G σ) :
    THX002.stateOperator σ = ((tiltMoment p d G : ℂ)⁻¹) •
      (THW076.expOnScalar hG ∘L THX002.stateOperator (gibbs p d p.N (fun _ => 0)) ∘L
        THW076.expOnScalar hG) := by
  have := THX002.configLaw_sigmaFinite p.geometry p.N
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [THX002.stateOperator_pair hσ, THX002.statePair_kernel_integral hσ]
  simp only [smul_apply, inner_smul_right,
    ContinuousLinearMap.comp_apply, THW076.expOnScalar_inner_right,
    THX002.stateOperator_pair hd, THX002.statePair_kernel_integral hd]
  rw [← integral_const_mul]
  have hprod := Measure.ae_prod_iff_ae_ae
    (μ := configLaw p.geometry p.N) (ν := configLaw p.geometry p.N) (by
    exact measurableSet_eq_fun (THX002.stateKernel_measurable σ)
      (((hG.2.2.1.choose_spec.continuous.measurable.exp.complex_ofReal.comp measurable_fst).mul
        (THX002.stateKernel_measurable (gibbs p d p.N (fun _ => 0)))).mul
        (hG.2.2.1.choose_spec.continuous.measurable.exp.complex_ofReal.comp measurable_snd)
        |>.div_const (tiltMoment p d G : ℂ)))
  have ht' := hprod.mpr ht
  apply integral_congr_ae
  filter_upwards [ht', Measure.quasiMeasurePreserving_fst.ae (THW076.expOnScalar_coe hG u),
    Measure.quasiMeasurePreserving_snd.ae (THW076.expOnScalar_coe hG v)] with Z hZ hu hv
  simp only [hZ, hu, hv, star_mul, Complex.star_def, Complex.conj_ofReal,
    Function.comp_apply, Pi.mul_apply]
  ring

def normalizedTilt {p : Parameters} {d : ThermalData p.geometry}
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    (B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N) :
    Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N :=
  ((Real.sqrt (tiltMoment p d G))⁻¹ : ℂ) • (THW076.expOnScalar hG ∘L B)

theorem normalizedTilt_pair {p : Parameters} {d : ThermalData p.geometry}
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G)
    (B : Scalar p.geometry p.N →L[ℂ] Scalar p.geometry p.N)
    (hM : 0 < tiltMoment p d G) (u v : Scalar p.geometry p.N) :
    inner ℂ (normalizedTilt (d := d) hG B u) (normalizedTilt (d := d) hG B v) =
      ((tiltMoment p d G : ℂ)⁻¹) *
        inner ℂ (THW076.expOnScalar hG (B u)) (THW076.expOnScalar hG (B v)) := by
  have hs : (Real.sqrt (tiltMoment p d G) : ℂ) ^ 2 = (tiltMoment p d G : ℂ) := by
    exact_mod_cast Real.sq_sqrt hM.le
  simp only [normalizedTilt, smul_apply,
    ContinuousLinearMap.comp_apply, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal]
  rw [← mul_assoc]
  congr 1
  rw [← mul_inv, ← pow_two]
  rw [hs]

end SFLean.Full.W.ACAL39

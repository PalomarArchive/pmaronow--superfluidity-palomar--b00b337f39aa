module

public import SFLean.W.ACAL37.Moments
public import SFLean.W.THX006.FormSpectralization

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL37

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW076

def weightedJet {g : Geometry} {j : ℕ} (γ : State g j) (k : ℕ) : Jet g j :=
  (Real.sqrt (γ.weight k) : ℂ) • γ.vector k

theorem weightedJet_scalar_norm_sq {g : Geometry} {j : ℕ}
    (γ : State g j) (hw : ∀ k, 0 ≤ γ.weight k) (k : ℕ) :
    ‖(weightedJet γ k).1‖ ^ 2 = γ.weight k * ‖(γ.vector k).1‖ ^ 2 := by
  simp only [weightedJet, Prod.smul_fst, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw k)]

theorem weightedJet_kinetic {g : Geometry} {j : ℕ}
    (γ : State g j) (hw : ∀ k, 0 ≤ γ.weight k) (k : ℕ) :
    kinetic (weightedJet γ k) = γ.weight k * kinetic (γ.vector k) := by
  rw [weightedJet, SFLean.Full.W.THX006.kinetic_smul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw k)]

theorem weightedJet_memLp {g : Geometry} {j : ℕ} {r : ℝ}
    {γ : State g j} (hγ : stateValid r univ γ) (hk : finiteKinetic γ) :
    MemLp (weightedJet γ) 2 Measure.count := by
  apply SFLean.Full.W.THX006.jet_memLp
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  · apply integrable_count_iff.mpr
    simpa only [weightedJet_scalar_norm_sq γ hγ.1,
      SFLean.Full.W.THW025.weight_mul_norm_sq
        (SFLean.Full.W.THX006.stateValid_spectral hγ),
      Real.norm_of_nonneg (hγ.1 _)] using hγ.2.1.summable
  · apply integrable_count_iff.mpr
    simpa only [weightedJet_kinetic γ hγ.1,
      Real.norm_of_nonneg (mul_nonneg (hγ.1 _) (kinetic_nonneg _))] using
        (show Summable (fun k => γ.weight k * kinetic (γ.vector k)) from hk)

theorem weightedJet_mem_formDomain {g : Geometry} {j : ℕ} {r : ℝ}
    {γ : State g j} (hγ : stateValid r univ γ) (k : ℕ) :
    weightedJet γ k ∈ formDomain g r j univ true := by
  by_cases hw : 0 < γ.weight k
  · exact (SFLean.Full.W.THW019.formSubmodule g r j univ true).smul_mem _
      (hγ.2.2.1 k hw).1
  · have hz : γ.weight k = 0 := le_antisymm (le_of_not_gt hw) (hγ.1 k)
    simp only [weightedJet, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    exact (SFLean.Full.W.THW019.formSubmodule g r j univ true).zero_mem

theorem expOnScalar_norm_sq {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    ‖expOnScalar hG u‖ ^ 2 =
      ∫ X, Real.exp (2 * G X) * ‖u X‖ ^ 2 ∂configLaw g j := by
  rw [← SFLean.Full.W.THW023.scalar_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [expOnScalar_coe hG u] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ← Real.exp_nat_mul]
  rfl

theorem exp_weightedJet_mass (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (G : Config p.N → ℝ) (hG : multiplierValid p.geometry p.N G) :
    (∫ k : ℕ, ‖(expOnJet hG
      (weightedJet (gibbs p d p.N (fun _ => 0)) k)).1‖ ^ 2 ∂Measure.count) =
      tiltMoment p d G := by
  let γ := gibbs p d p.N (fun _ => 0)
  have hγ : stateValid (radius p) univ γ := (gibbs_zero_valid p d hd).2.1
  have hv := (expOnJet hG).comp_memLp'
    (weightedJet_memLp hγ (gibbs_zero_valid p d hd).2.2.1)
  have hi := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  have hs := (SFLean.Full.W.THW023.StateLawStatement_holds _ _ _ _ γ hγ).2
    (fun X => Real.exp (2 * G X))
    ((measurable_const.mul (multiplier_measurable hG)).exp) (exp_double_bounded hG)
  dsimp only [Function.comp_def] at hi
  change (∫ k : ℕ, ‖(expOnJet hG (weightedJet γ k)).1‖ ^ 2 ∂Measure.count) = _
  rw [integral_countable hi]
  simp only [count_real_singleton, one_smul]
  change _ = expect γ (fun X => Real.exp (2 * G X))
  rw [hs.2]
  apply tsum_congr
  intro k
  change ‖expOnScalar hG ((Real.sqrt (γ.weight k) : ℂ) • (γ.vector k).1)‖ ^ 2 = _
  rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (hγ.1 k), expOnScalar_norm_sq]

theorem tilted_covariance_state
    (hmul : SFLean.Full.Contrib.ACAL.MultiplierDomainStatement)
    (p : Parameters) (d : ThermalData p.geometry) (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (G : Config p.N → ℝ) (hG : multiplierValid p.geometry p.N G) :
    ∃ v : ℕ → Jet p.geometry p.N,
      MemLp v 2 Measure.count ∧
      (∀ k, v k ∈ formDomain p.geometry (radius p) p.N univ true) ∧
      (∫ k : ℕ, ‖(v k).1‖ ^ 2 ∂Measure.count) = 1 ∧
      (∀ k, (v k).1 =ᵐ[configLaw p.geometry p.N] fun X =>
        (Real.sqrt ((tiltMoment p d G)⁻¹) : ℂ) *
          (Real.exp (G X) : ℂ) * (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) : ℂ) *
            ((gibbs p d p.N (fun _ => 0)).vector k).1 X) ∧
      ∃ σ : State p.geometry p.N, stateValid (radius p) univ σ ∧
        ∀ u w : Scalar p.geometry p.N, statePair σ u w =
          ∫ k : ℕ, inner ℂ u (v k).1 * inner ℂ (v k).1 w ∂Measure.count := by
  let γ := gibbs p d p.N (fun _ => 0)
  let a : ℂ := (Real.sqrt ((tiltMoment p d G)⁻¹) : ℝ)
  let v : ℕ → Jet p.geometry p.N := fun k => a • expOnJet hG (weightedJet γ k)
  have hγ := (gibbs_zero_valid p d hd).2.1
  have hM := (tilt_moment_integrable_pos p d hd G hG).2
  have hv : MemLp v 2 Measure.count :=
    ((expOnJet hG).comp_memLp'
      (weightedJet_memLp hγ (gibbs_zero_valid p d hd).2.2.1)).const_smul a
  have hf (k : ℕ) : v k ∈ formDomain p.geometry (radius p) p.N univ true :=
    (SFLean.Full.W.THW019.formSubmodule _ _ _ _ _).smul_mem a
      (hmul p hp.1 G hG _ (weightedJet_mem_formDomain hγ k))
  have hmass : (∫ k : ℕ, ‖(v k).1‖ ^ 2 ∂Measure.count) = 1 := by
    simp only [v, Prod.smul_fst, norm_smul, mul_pow, a,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (inv_nonneg.mpr hM.le), integral_const_mul,
      exp_weightedJet_mass p d hd G hG, inv_mul_cancel₀ hM.ne']
  refine ⟨v, hv, hf, hmass, ?_,
    SFLean.Full.W.THX006.covariance_form_state hv (ae_of_all _ hf) hmass⟩
  intro k
  filter_upwards [Lp.coeFn_smul a (expOnJet hG (weightedJet γ k)).1,
    expOnScalar_coe hG (weightedJet γ k).1,
    Lp.coeFn_smul (Real.sqrt (γ.weight k) : ℂ) (γ.vector k).1] with X ha he hw
  change (a • (expOnJet hG (weightedJet γ k)).1) X = _
  rw [ha]
  change a * (expOnScalar hG (weightedJet γ k).1) X = _
  rw [he]
  change a * ((Real.exp (G X) : ℂ) *
    ((Real.sqrt (γ.weight k) : ℂ) • (γ.vector k).1) X) = _
  rw [hw]
  simp only [a, γ, Pi.smul_apply, smul_eq_mul]
  ring

end SFLean.Full.W.ACAL37

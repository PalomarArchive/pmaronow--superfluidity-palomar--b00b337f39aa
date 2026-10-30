module

public import SFLean.W.ACAL42.Ensembles

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.ACAL42
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL42

theorem TiltEnergyStatement_of_residuals
    (henergy : KernelEnsembleEnergyStatement)
    (hposition : KernelEnsemblePositionStatement)
    (hcompanion : CompanionEnergyStatement) :
    SFLean.Full.Contrib.ACAL.TiltEnergyStatement := by
  intro hproduct p d hp hd hw hhalf G hG sigma tau hsigma hksigma htau hktau htilt hcomp
  have hzero : boundedField (fun _ : Point => 0) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  let gamma := gibbs p d p.N (fun _ => 0)
  let u := d.eigenjet p.N (fun _ => 0)
  let e := fun k => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal
  let M := tiltMoment p d G
  have hM : 0 < M := tiltMoment_pos hd hG
  have hgamma := hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hzero
  have hvalid : stateValid (radius p) univ gamma := hgamma.2.1
  have ha : ∀ k, 0 ≤ gamma.weight k := hvalid.1
  have has : Summable gamma.weight := hvalid.2.1.summable
  obtain ⟨_, heigen, ho, _⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) hzero
  have he (k : ℕ) : e k = kinetic (u k) := by
    simpa only [fieldEnergy, potential, particleSum, Finset.sum_const_zero, zero_mul,
      integral_zero, sub_zero] using
      THX005.eigenvalue_eq_fieldEnergy (heigen k) (ho.norm_eq_one k)
  choose v hvform hvscalar _ hvenergy using
    fun k => hproduct p hp.1 G hG (e k) (u k) (heigen k)
  have hv (k : ℕ) : (v k).1 = THW076.expOnScalar hG (u k).1 := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans (hvscalar k) (THW076.expOnScalar_coe hG (u k).1).symm
  have hnorm : Summable (fun k => gamma.weight k * ‖(v k).1‖^2) := by
    simpa only [hv] using weighted_norm_summable hG ha has (fun k => ho.norm_eq_one k)
  obtain ⟨hE, hD, hK⟩ := weighted_product_summable hG ha has
    (fun k => ho.norm_eq_one k) he hgamma.2.2.1 hv hvenergy
  let rho : State p.geometry p.N := ⟨fun k => gamma.weight k / M, v⟩
  have hrho : ∀ k, 0 ≤ rho.weight k := fun k => div_nonneg (ha k) hM.le
  have hrhonorm : Summable (fun k => rho.weight k * ‖(rho.vector k).1‖^2) := by
    simpa only [rho, div_mul_eq_mul_div] using hnorm.div_const M
  have hrhok : finiteKinetic rho := by
    simpa only [finiteKinetic, rho, div_mul_eq_mul_div] using hK.div_const M
  have hkernel : ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
      stateKernel sigma X Y = stateKernel rho X Y := by
    have hr := tilted_ensemble_kernel hG gamma v M hv
    filter_upwards [htilt, hr] with X hX hXrho
    filter_upwards [hX, hXrho] with Y hY hYrho
    exact hY.trans hYrho.symm
  have henergySigma := henergy p.geometry hp.1 (radius p) p.N sigma rho hsigma hksigma
    hrho (fun k _ => hvform k) hrhonorm hrhok hkernel
  have hlaw := hposition p.geometry (radius p) p.N sigma rho hsigma hrho hrhonorm hkernel
  have hgradient := gradient_expect_of_ensemble hG hsigma v hM ha hv hlaw
  have hcompSum : HasSum (fun k => gamma.weight k * (e k * ‖(v k).1‖^2))
      (M * stateKinetic tau) := by
    simpa only [hv] using
      hcompanion p d hp hd hw hhalf G hG tau htau hktau hcomp hM
  have hsum : (∑' k, gamma.weight k * kinetic (v k)) =
      (∑' k, gamma.weight k * (e k * ‖(v k).1‖^2)) +
      ∑' k, gamma.weight k *
        ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(u k).1 X‖^2
          ∂configLaw p.geometry p.N := by
    rw [← hE.tsum_add hD]
    apply tsum_congr
    intro k
    rw [hvenergy k, mul_add]
  rw [henergySigma]
  change (∑' k, (gamma.weight k / M) * kinetic (v k)) = _
  simp_rw [div_mul_eq_mul_div]
  rw [tsum_div_const, hsum, hcompSum.tsum_eq, hgradient, add_div]
  congr 1
  exact mul_div_cancel_left₀ _ hM.ne'

end SFLean.Full.W.ACAL42

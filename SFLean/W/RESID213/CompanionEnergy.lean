module

public import SFLean.W.RESID213.StateEnergy
public import SFLean.Full.Contrib.RESID213.Diagonal
public import SFLean.W.ACAL42.Weights

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID213
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem companion_energy_summable {p : Parameters} {d : ThermalData p.geometry}
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G) :
    Summable (fun k => (gibbs p d p.N (fun _ => 0)).weight k *
      ((spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal *
        ‖THW076.expOnScalar hG (d.eigenjet p.N (fun _ => 0) k).1‖ ^ 2)) := by
  have hzero : boundedField (fun _ : Point => (0 : ℝ)) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hvalid := hd.2.2.1 p.N hd.2.2.2.2 _ hzero
  obtain ⟨_, he, ho, _⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2 _ hzero
  have hs : Summable (fun k => (gibbs p d p.N (fun _ => 0)).weight k *
      (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal) := by
    apply hvalid.2.2.1.congr
    intro k
    have heq := THX005.eigenvalue_eq_fieldEnergy (he k) (ho.norm_eq_one k)
    simp only [fieldEnergy, potential, particleSum, Finset.sum_const_zero,
      zero_mul, integral_zero, sub_zero] at heq
    change _ * kinetic (d.eigenjet p.N (fun _ => 0) k) = _
    rw [← heq]
  have hbound (k : ℕ) :
      ‖THW076.expOnScalar hG (d.eigenjet p.N (fun _ => 0) k).1‖ ^ 2 ≤
        ‖THW076.expOnScalar hG‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa only [ho.norm_eq_one k, mul_one] using
      (THW076.expOnScalar hG).le_opNorm (d.eigenjet p.N (fun _ => 0) k).1
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hvalid.2.1.1 k)
    (mul_nonneg (eigen_energy_nonneg ho he k) (sq_nonneg _))) ?_
      (hs.mul_right (‖THW076.expOnScalar hG‖ ^ 2))
  intro k
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hbound k)
    (mul_nonneg (hvalid.2.1.1 k) (eigen_energy_nonneg ho he k))

theorem CompanionEnergyStatement_of_residual
    (hdiag : SFLean.Full.Contrib.RESID213.CompanionDiagonalStatement) :
    SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement := by
  intro p d hp hd _hw hhalf G hG tau htau hK hc hM
  have hzero : boundedField (fun _ : Point => (0 : ℝ)) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨_, he, ho, hspan⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2 _ hzero
  have hs := (state_spectral_energy_hasSum ho he hspan htau hK).mul_left
    (tiltMoment p d G)
  apply hs.congr_fun
  intro k
  calc
    _ = (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal *
        ((gibbs p d p.N (fun _ => 0)).weight k *
          ‖THW076.expOnScalar hG (d.eigenjet p.N (fun _ => 0) k).1‖ ^ 2) := by ring
    _ = _ := by
      rw [← hdiag p d hp hd hhalf G hG tau htau hc hM k]
      ring

end SFLean.Full.W.RESID213

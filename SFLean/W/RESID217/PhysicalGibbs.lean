module

public import SFLean.W.RESID217.AmbientBasis
public import SFLean.W.RESID217.SupportedRelative
public import SFLean.W.ACAL43.Reference
public import SFLean.Full.Contrib.ACAL45.Residuals

@[expose] public section

noncomputable section
open Set
open scoped Topology BigOperators ENNReal

namespace SFLean.Full.W.RESID217
open SFLean.Full.Thermal.Energy
open SFLean.Full.Entropy.Vendor.QuantumTrace

theorem PhysicalGibbsRelativeIdentityStatement_holds :
    SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement := by
  classical
  intro p d hp hd a σ hσ hK hS r hr hfirst hsecond
  let v := d.eigenjet p.N (fun _ => 0)
  let e := fun k => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal
  let u := fun k => p.T⁻¹ * e k
  let Γ := gibbs p d p.N (fun _ => 0)
  obtain ⟨hf, he, hv, hc⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0)
    ACAL43.zero_boundedField
  have hΓ := hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) ACAL43.zero_boundedField
  have hspec := THW062.spectralStateValid_of_stateValid hσ
  have hΓspec := THW062.spectralStateValid_of_stateValid hΓ.2.1
  have hheat : Summable (fun k => Real.exp (-u k)) := by
    simpa only [u, e, neg_mul] using
      THW024.spectral_heat_summable hp.2.1.ne' hΓ.1 hf
  have hweight (k : ℕ) : Γ.weight k = gibbsWeight u k := by
    simpa only [Γ, gibbsWeight, heatPartition, SFLean.Full.Entropy.partition,
      u, e, neg_mul] using ACAL43.certified_gibbs_weight p d hp hd k
  have hpos (k : ℕ) : 0 < Γ.weight k := by
    rw [hweight]
    exact gibbsWeight_pos u hheat k
  obtain ⟨w, c, ι, hinj, hcv⟩ := exists_extended_basis hv
  let q := Function.extend ι Γ.weight 0
  have hq : SFLean.Full.Entropy.Spectral c r.second q := by
    rw [hsecond]
    exact stateOperator_extension_spectral hΓspec hpos c ι hinj hcv
  have hq1 := ENW006.eigenvalues_hasSum a c hr.2.1 q hq.2
  have hp1 := ENW006.eigenvalues_hasSum a r.firstBasis hr.1 r.firstEigenvalue hr.2.2.1.2
  have hdiag (k : ℕ) : SFLean.Full.Entropy.diagonal c r.first (ι k) =
      THX005.spectralDiagonal σ v k := by
    change (inner ℂ (c (ι k)) (r.first (c (ι k)))).re = _
    rw [hfirst, hcv]
    exact stateOperator_diagonal hspec v k
  have hmass : HasSum (THX005.spectralDiagonal σ v) 1 :=
    (THX005.state_spectral_energy_bound hσ hK ACAL43.zero_boundedField
      (M := 0) (by simp) hv he hc).1
  have henergy := state_kinetic_expansion hσ hK hv he hc
  have hcross : HasSum
      (fun k => SFLean.Full.Entropy.diagonal c r.first (ι k) * (-Real.log (q (ι k))))
      (p.T⁻¹ * stateKinetic σ + Real.log (heatPartition u)) := by
    convert (henergy.mul_left p.T⁻¹).add (hmass.mul_right (Real.log (heatPartition u)))
      using 1
    · funext k
      rw [hdiag, show q (ι k) = Γ.weight k from hinj.extend_apply _ _ _,
        hweight, log_gibbsWeight u hheat]
      dsimp only [u, e, v]
      ring
    · ring
  have hcross' : HasSum
      (fun l => SFLean.Full.Entropy.diagonal c r.first l * (-Real.log (q l)))
      (p.T⁻¹ * stateKinetic σ + Real.log (heatPartition u)) := by
    have hz (l : w) (hl : l ∉ range ι) :
        SFLean.Full.Entropy.diagonal c r.first l * (-Real.log (q l)) = 0 := by
      rw [show q l = 0 from Function.extend_apply' _ _ _ hl]
      simp
    exact (hinj.hasSum_iff hz).mp hcross
  have hzero (i : ℕ) (l : w) (hl : q l = 0) :
      basisOverlap r.firstBasis c i l * r.firstEigenvalue i = 0 := by
    have houtside : l ∉ range ι := by
      rintro ⟨k, rfl⟩
      have hh : q (ι k) = Γ.weight k := hinj.extend_apply _ _ _
      exact (hpos k).ne' (hh.symm.trans hl)
    have hz : r.first (c l) = 0 := by
      rw [hfirst]
      exact stateOperator_complement_zero hσ hc c ι hcv l houtside
    have hh := hasSum_quadratic_eigenbasis r.firstBasis r.first
      r.firstEigenvalue hr.2.2.1.2 (c l)
    have ht : (∑' k, r.firstEigenvalue k * ‖inner ℂ (r.firstBasis k) (c l)‖ ^ 2) = 0 := by
      simpa only [hz, inner_zero_right, Complex.zero_re] using hh.tsum_eq
    have hle := hh.summable.le_tsum i
      (fun k _ => mul_nonneg (hr.2.2.1.1 k) (sq_nonneg _))
    rw [ht] at hle
    have heq := le_antisymm hle (mul_nonneg (hr.2.2.1.1 i) (sq_nonneg _))
    change ‖inner ℂ (c l) (r.firstBasis i)‖ ^ 2 * r.firstEigenvalue i = 0
    rw [norm_inner_symm (c l) (r.firstBasis i), mul_comm]
    exact heq
  have hent : HasSum (fun i => Real.negMulLog (r.firstEigenvalue i)) (entropy σ) := by
    apply hasSum_entropy_eigenvalues a r.firstBasis hr.1.1 hr.1.2
      r.firstEigenvalue hr.2.2.1.2
    rw [hfirst]
    exact THX002.stateOperator_entropy_hasSum hspec hS a
  have hC : HasSum (fun l => StochasticOverlap.diagonal (basisOverlap r.firstBasis c)
      r.firstEigenvalue l * (-Real.log (q l)))
      (p.T⁻¹ * stateKinetic σ + Real.log (heatPartition u)) := by
    simpa only [SFLean.Full.Entropy.diagonal,
      basisOverlap_diagonal r.firstBasis c r.first r.firstEigenvalue
      hr.2.2.1.2] using hcross'
  have hid := supported_relative_identity r.firstBasis c r.firstEigenvalue q
    hr.2.2.1.1 hq.1 hp1 hq1 hzero hent hC
  have hb := ENW016.relativeEntropy_basis_independent hr.1.1.isSymmetric hr.2.1.1.isSymmetric
    r.firstBasis r.firstEigenvalue hr.2.2.1 r.firstBasis r.firstEigenvalue hr.2.2.1
    r.secondBasis r.secondEigenvalue hr.2.2.2 c q hq
  change SFLean.Full.Entropy.relativeEntropy r.firstBasis r.firstEigenvalue
    r.secondBasis r.secondEigenvalue = _
  rw [hb, hid]
  have hZ : heatPartition u = (partition p p.N (fun _ => 0)).toReal := by
    rw [THW024.partition_toReal_eq_entropy_partition hp.2.1.ne' hf]
    simp only [heatPartition, SFLean.Full.Entropy.partition, u, e, neg_mul]
  rw [hZ]
  congr 1
  simp only [functional, particleSum, Finset.sum_const_zero, expect, MeasureTheory.integral_zero,
    sub_zero, freeEnergy, ite_eq_left hΓ.1]
  field_simp [hp.2.2.2.1.ne']
  ring

end SFLean.Full.W.RESID217

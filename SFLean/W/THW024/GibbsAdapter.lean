module

public import SFLean.Full.Thermal.Energy.Foundations
public import SFLean.Full.Entropy.Gibbs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW024

open SFLean.Full.Thermal.Energy

theorem heatWeight_of_finite {T : ℝ} {e : EReal} (htop : e ≠ ⊤) (hbot : e ≠ ⊥) :
    heatWeight T e = ENNReal.ofReal (Real.exp (-e.toReal / T)) := by
  simp only [heatWeight, ite_eq_right htop, ite_eq_right hbot]

theorem spectral_heat_summable {p : Parameters} {j : ℕ} {W : Point → ℝ}
    (hj : j ≠ 0) (hZ : partitionValid p j W)
    (hf : ∀ k, spectralLevel p.geometry (radius p) j W k ≠ ⊥ ∧
      spectralLevel p.geometry (radius p) j W k ≠ ⊤) :
    Summable (fun k => Real.exp
      (-p.T⁻¹ * (spectralLevel p.geometry (radius p) j W k).toReal)) := by
  have hw (k : ℕ) := heatWeight_of_finite (T := p.T) (hf k).2 (hf k).1
  have hs : (∑' k, ENNReal.ofReal (Real.exp
      (-(spectralLevel p.geometry (radius p) j W k).toReal / p.T))) ≠ ⊤ := by
    simpa only [partition, ite_eq_right hj, hw] using hZ.2
  have hreal := ENNReal.summable_toReal hs
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  convert hreal using 1
  ext k
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem partition_toReal_eq_entropy_partition {p : Parameters} {j : ℕ} {W : Point → ℝ}
    (hj : j ≠ 0)
    (hf : ∀ k, spectralLevel p.geometry (radius p) j W k ≠ ⊥ ∧
      spectralLevel p.geometry (radius p) j W k ≠ ⊤) :
    (partition p j W).toReal = SFLean.Full.Entropy.partition
      (fun k => (spectralLevel p.geometry (radius p) j W k).toReal) p.T⁻¹ := by
  have hw (k : ℕ) := heatWeight_of_finite (T := p.T) (hf k).2 (hf k).1
  rw [partition, ite_eq_right hj]
  simp_rw [hw]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, SFLean.Full.Entropy.partition]
  apply tsum_congr
  intro k
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem gibbs_variation_of_trace_data
    {p : Parameters} {j : ℕ} {W : Point → ℝ} {σ : State p.geometry j}
    (hT : 0 < p.T) (hj : j ≠ 0) (hZ : partitionValid p j W)
    (hf : ∀ k, spectralLevel p.geometry (radius p) j W k ≠ ⊥ ∧
      spectralLevel p.geometry (radius p) j W k ≠ ⊤)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type*} (a : HilbertBasis I ℂ H) (b : HilbertBasis ℕ ℂ H)
    (A : H →L[ℂ] H) (hA : SFLean.Full.Entropy.Density a A)
    (hE : SFLean.Full.Entropy.FiniteEnergy b
      (fun k => (spectralLevel p.geometry (radius p) j W k).toReal) A)
    (henergy : SFLean.Full.Entropy.energy b
      (fun k => (spectralLevel p.geometry (radius p) j W k).toReal) A ≤
        stateKinetic σ - expect σ (particleSum W))
    (hentropy : entropy σ ≤ SFLean.Full.Entropy.entropy a A) :
    freeEnergy p j W ≤ functional p W σ := by
  have h := (SFLean.Full.Entropy.finite_energy_entropy a b
    (fun k => (spectralLevel p.geometry (radius p) j W k).toReal)
    p.T⁻¹ (inv_pos.mpr hT) (spectral_heat_summable hj hZ hf) A hA hE).2
  rw [← partition_toReal_eq_entropy_partition hj hf] at h
  have ht := mul_le_mul_of_nonneg_left h hT.le
  have hs := mul_le_mul_of_nonneg_left hentropy hT.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at ht
  simp only [freeEnergy, ite_eq_left hZ, functional]
  linarith

end SFLean.Full.W.THW024

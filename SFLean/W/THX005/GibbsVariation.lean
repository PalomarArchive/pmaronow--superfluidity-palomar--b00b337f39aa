module

public import SFLean.W.THX005.SpectralEntropy
public import SFLean.W.THW024.GibbsAdapter

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX005

open SFLean.Full.Thermal.Energy
open SFLean.Full.Entropy.Vendor.QuantumTrace

theorem gibbs_variation_of_eigenbasis
    {p : Parameters} {j : ℕ} {W : Point → ℝ} {σ : State p.geometry j}
    (hj : j ≠ 0) (hW : boundedField W) (hZ : partitionValid p j W)
    (hσ : stateValid (radius p) univ σ) (hK : finiteKinetic σ) (hS : finiteEntropy σ)
    (v : ℕ → Jet p.geometry j)
    (hf : ∀ k, spectralLevel p.geometry (radius p) j W k ≠ ⊥ ∧
      spectralLevel p.geometry (radius p) j W k ≠ ⊤)
    (he : ∀ k, weakEigenvector p.geometry (radius p) j W
      (spectralLevel p.geometry (radius p) j W k).toReal (v k))
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true) :
    freeEnergy p j W ≤ functional p W σ := by
  let e : ℕ → ℝ := fun k => (spectralLevel p.geometry (radius p) j W k).toReal
  obtain ⟨M, _, hWM⟩ := hW.2
  let C : ℝ := (j : ℝ) * M
  have hheat := THW024.spectral_heat_summable hj hZ hf
  have hh : Summable (fun k => Real.exp (-e k / p.T)) := by
    convert hheat using 1
    funext k
    congr 1
    dsimp only [e]
    ring
  have hT : 0 < p.T := temperature_pos_of_heat
    (fun k => weakEigenvalue_lower hW hWM hv he k) hh
  obtain ⟨hd, hdE, hdle⟩ := state_spectral_energy_bound hσ hK hW hWM hv he hc
  let Ebar : ℝ := (∑' k, (e k + C) * spectralDiagonal σ v k) - C
  have hE : HasSum (fun k => e k * spectralDiagonal σ v k) Ebar := by
    convert hdE.hasSum.sub (hd.mul_left C) using 1
    · funext k
      dsimp only [e, C]
      ring
    · simp only [mul_one, Ebar, e, C]
  have hEle : Ebar ≤ stateKinetic σ - expect σ (particleSum W) := by
    dsimp only [Ebar, e, C]
    linarith
  let u : ℕ → ℝ := fun k => p.T⁻¹ * e k
  have hu : Summable (fun k => Real.exp (-u k)) := by
    simpa only [u, e, neg_mul] using hheat
  have hcross : HasSum
      (fun k => spectralDiagonal σ v k * (-Real.log (gibbsWeight u k)))
      (p.T⁻¹ * Ebar + Real.log (heatPartition u)) := by
    convert (hE.mul_left p.T⁻¹).add (hd.mul_right (Real.log (heatPartition u))) using 1
    · funext k
      rw [log_gibbsWeight u hu]
      dsimp only [u]
      ring
    · simp only [one_mul]
  have hEnt := state_entropy_le_spectral_crossEntropy hσ hS hv hc
    (gibbsWeight_pos u hu) (gibbsWeight_hasSum u hu) hcross
  have hpart : heatPartition u = (partition p j W).toReal := by
    rw [THW024.partition_toReal_eq_entropy_partition hj hf]
    simp only [heatPartition, SFLean.Full.Entropy.partition, u, e, neg_mul]
  rw [hpart] at hEnt
  have hbound := mul_le_mul_of_nonneg_left hEnt hT.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at hbound
  simp only [freeEnergy, ite_eq_left hZ, functional]
  linarith

theorem gibbsVariation_of_minmax (p : Parameters) (d : ThermalData p.geometry)
    (hb : MinmaxBasisStatement p d) : GibbsVariationStatement p := by
  intro j W hW hZ σ hσ hK hS _
  by_cases hj : j = 0
  · subst j
    exact THW024.gibbs_variation_vacuum p W σ hσ
  · obtain ⟨hf, he, hv, hc⟩ := hb j (Nat.pos_of_ne_zero hj)
      (THW024.state_nonzero_sector hσ) W hW
    exact gibbs_variation_of_eigenbasis hj hW hZ hσ hK hS (d.eigenjet j W) hf he hv hc

end SFLean.Full.W.THX005

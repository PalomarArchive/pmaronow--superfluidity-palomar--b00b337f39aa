module

public import SFLean.Full.Contrib.CCAL.Kernels
public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THW018.ScalarCore
public import SFLean.W.THW019.FormLinearity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL68
open SFLean.Full.Thermal.Energy

theorem scalar_zero_of_empty_sector (g : Geometry) (r : ℝ) (j : ℕ)
    (hn : ¬ nonzeroSector g r j) (u : Jet g j)
    (hu : u ∈ formDomain g r j univ true) : u.1 = 0 := by
  by_contra hz
  have hnorm : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  apply hn
  refine ⟨(‖u.1‖⁻¹ : ℂ) • u,
    (THW019.formSubmodule g r j univ true).smul_mem _ hu, ?_⟩
  simp only [Prod.smul_fst, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, inv_mul_cancel₀ hnorm]

theorem jet_zero_of_empty_sector (g : Geometry) (r : ℝ) (j : ℕ)
    (hn : ¬ nonzeroSector g r j) (u : Jet g j)
    (hu : u ∈ formDomain g r j univ true) : u = 0 := by
  have hs := scalar_zero_of_empty_sector g r j hn u hu
  exact Prod.ext hs (THW021.form_derivative_zero_of_scalar_zero g r j univ true u hu hs)

theorem carrier_zero_of_empty_sector (g : Geometry) (r : ℝ) (j : ℕ)
    (hn : ¬ nonzeroSector g r j) : scalarCarrier g r j true = {0} := by
  have he : Prod.fst '' formDomain g r j univ true = ({0} : Set (Scalar g j)) := by
    apply Subset.antisymm
    · rintro f ⟨u, hu, rfl⟩
      exact scalar_zero_of_empty_sector g r j hn u hu
    · rintro f rfl
      exact ⟨0, (THW019.formSubmodule g r j univ true).zero_mem, rfl⟩
  rw [scalarCarrier, he, closure_singleton]

theorem spectralLevel_empty_sector (g : Geometry) (r : ℝ) (j : ℕ)
    (hn : ¬ nonzeroSector g r j) (W : Point → ℝ) (k : ℕ) :
    spectralLevel g r j W k = ⊤ := by
  have he : {e | ∃ E : Submodule ℂ (Jet g j), FiniteDimensional ℂ E ∧
      Module.finrank ℂ E = k + 1 ∧ (E : Set (Jet g j)) ⊆ formDomain g r j univ true ∧
        e = levelSup (fieldEnergy W) E} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨E, _, hdim, hE, _⟩
    have hbot : E = ⊥ := by
      apply le_antisymm _ bot_le
      intro u hu
      exact jet_zero_of_empty_sector g r j hn u (hE hu)
    rw [hbot, finrank_bot] at hdim
    omega
  simp only [spectralLevel, minmaxOn, he, sInf_empty]

theorem partition_empty_sector (p : Parameters) (j : ℕ) (hj : j ≠ 0)
    (hn : ¬ nonzeroSector p.geometry (radius p) j) (W : Point → ℝ) :
    partition p j W = 0 := by
  simp [partition, hj, spectralLevel_empty_sector _ _ _ hn, heatWeight]

theorem splitKernel_vacuum (p : Parameters) (h : HeatKernelData p.geometry)
    (hp : parametersValid p)
    (hr : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (W : Point → ℝ) (hW : boundedField W) (X Y : Config 0) :
    splitKernel p.geometry h (radius p) 0 W p.T⁻¹ X Y = 1 := by
  have hradius : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ / 2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  let := THW018.pointLaw_sigmaFinite p.geometry
  simp [splitKernel, hr.1 _ _ _ hradius hW ht, configLaw, measureReal_def]

theorem symmetricTrace_vacuum (p : Parameters) (h : HeatKernelData p.geometry)
    (hp : parametersValid p)
    (hr : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (W : Point → ℝ) (hW : boundedField W) :
    partition p 0 W = ENNReal.ofReal ((Nat.factorial 0 : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin 0), ∫⁻ X : Config 0,
        ENNReal.ofReal (splitKernel p.geometry h (radius p) 0 W p.T⁻¹ X
          (fun i => X (π i))) ∂configLaw p.geometry 0 := by
  simp [partition_vacuum, splitKernel_vacuum p h hp hr W hW, configLaw]

end SFLean.Full.W.CCAL68

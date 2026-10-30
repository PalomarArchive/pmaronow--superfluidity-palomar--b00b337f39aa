module

public import SFLean.W.RESID327.KernelLaws
public import SFLean.W.RESID222.Convolution

@[expose] public section

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID327
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID327

theorem fixZero_inv (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (ARM.fixZero n π)⁻¹ = ARM.fixZero n π⁻¹ :=
  (map_inv (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n)) π).symm

theorem labelled_half_rows_of_empty
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    ∃ K : Config (n+1) → Scalar p.geometry (n+1),
      (∀ᵐ X ∂configLaw p.geometry (n+1),
        (K X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
          fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ)) ∧
      ∀ π : Equiv.Perm (Fin n), ∀ᵐ X ∂configLaw p.geometry (n+1),
        (fun Z => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) Z
          (fun i => X (ARM.fixZero n π i)) : ℂ)) =ᵐ[configLaw p.geometry (n+1)]
          (THW079.permutationCLM p.geometry (ARM.fixZero n π⁻¹) (K X) :
            Config (n+1) → ℂ) := by
  let := THW079.configLaw_sigmaFinite p.geometry (n+1)
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹/2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  have hz := (hres.2 (radius p) (n+1) W hr (by omega) hW).2.1 hempty (p.T⁻¹/2) ht
  have hm := (hres.2 (radius p) (n+1) W hr (by omega) hW).1 (p.T⁻¹/2) ht
  have hmeas : MeasurableSet {z : Config (n+1) × Config (n+1) |
      h.labelled (radius p) (n+1) W (p.T⁻¹/2) z.1 z.2 = 0} :=
    measurableSet_eq_fun hm measurable_const
  have hswap := (ae_ae_comm hmeas).mp hz
  refine ⟨fun _ => 0, ?_, ?_⟩
  · filter_upwards [hz] with X hX
    filter_upwards [hX, Lp.coeFn_zero ℂ 2 (configLaw p.geometry (n+1))] with Y hY h0
    simp only [h0, hY, Complex.ofReal_zero, Pi.zero_apply]
  · intro π
    have hπ := THW079.permuteConfig_preserving p.geometry (ARM.fixZero n π)
    have hcol := hπ.quasiMeasurePreserving.ae hswap
    filter_upwards [hcol] with X hX
    simp only [map_zero]
    filter_upwards [hX, Lp.coeFn_zero ℂ 2 (configLaw p.geometry (n+1))] with Z hZ h0
    change (h.labelled (radius p) (n+1) W (p.T⁻¹/2) Z
      (THW079.permuteConfig (ARM.fixZero n π) X) : ℂ) = (0 : Scalar p.geometry (n+1)) Z
    rw [hZ]
    simpa only [Complex.ofReal_zero, Pi.zero_apply] using h0.symm

theorem LabelledHalfRowsStatement_of_residuals
    (hsquare : LabelledKernelSquareStatement)
    (hperm : LabelledSpectralPermutationStatement) :
    SFLean.Full.Contrib.RESID222.LabelledHalfRowsStatement := by
  intro htr p hp h hres hpos n hn W hW
  by_cases hne : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1
  · let := THW079.configLaw_sigmaFinite p.geometry (n+1)
    let k := fun X Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ)
    have hk := hsquare htr p hp h hres hpos n hn W hW hne
    let K : Config (n+1) → Scalar p.geometry (n+1) :=
      SDX025.kernelSection (configLaw p.geometry (n+1)) k
    have hrow : ∀ᵐ X ∂configLaw p.geometry (n+1),
        (K X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)] k X := by
      filter_upwards [SDX025.kernel_slices_memLp (k := k) hk] with X hX
      exact SDX025.kernelSection_coe hX
    refine ⟨K, hrow, ?_⟩
    intro π
    have hlaw := labelled_kernel_laws hperm p hp h hres hpos n W hW hne hk
      (ARM.fixZero n π)
    filter_upwards [hrow, hlaw] with X hX hlawX
    have hπ := THW079.permuteConfig_preserving p.geometry (ARM.fixZero n π⁻¹)
    have hrep := hπ.quasiMeasurePreserving.ae_eq_comp hX
    filter_upwards [hlawX, hrep,
      THW079.coe_permutationCLM p.geometry (ARM.fixZero n π⁻¹) (K X)] with Z hZ hKZ hPZ
    rw [fixZero_inv] at hZ
    exact hZ.trans (hKZ.symm.trans hPZ.symm)
  · exact labelled_half_rows_of_empty p hp h hres n W hW hne

theorem DistinguishedHalfConvolutionStatement_of_residuals
    (hsquare : LabelledKernelSquareStatement)
    (hperm : LabelledSpectralPermutationStatement) :
    SFLean.Full.Contrib.RESID222.DistinguishedHalfConvolutionStatement :=
  RESID222.DistinguishedHalfConvolutionStatement_of_labelled_rows
    (LabelledHalfRowsStatement_of_residuals hsquare hperm)

end SFLean.Full.W.RESID327

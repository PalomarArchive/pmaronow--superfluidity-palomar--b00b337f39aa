module

public import SFLean.Full.Contrib.FRONT04.HalfKernelOrder
public import SFLean.W.CCAL69.HalfKernelTrace
public import SFLean.W.RESID4.Rows
public import SFLean.W.RESID4.Closures
public import SFLean.W.RESID327.KernelLaws
public import SFLean.W.RESID326.HalfSquare

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT04
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL69
open SFLean.Full.W.CCAL69

private theorem halfKernel_rows_memLp (p : Parameters) (hp : parametersValid p)
    (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (hne : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (halfKernel p h n W X Y : ℂ)) 2
        (configLaw p.geometry (n+1)) := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ / 2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  letI := SFLean.Full.W.THW079.configLaw_sigmaFinite p.geometry (n+1)
  let μ := configLaw p.geometry (n+1)
  let k : Config (n+1) → Config (n+1) → ℂ :=
    fun X Y => (h.labelled (radius p) (n+1) W (p.T⁻¹ / 2) X Y : ℂ)
  have hprod : MemLp (fun z : Config (n+1) × Config (n+1) => k z.1 z.2) 2
      (μ.prod μ) :=
    SFLean.Full.W.RESID4.labelled_kernel_memLp_of_trace
      SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds
      p.geometry hp.1 h hres (radius p) (n+1) W (p.T⁻¹ / 2) hr (by omega) hW ht hne
  have hslices := SFLean.Full.W.SDX025.kernel_slices_memLp hprod
  simpa only [μ, k, halfKernel] using hslices

private theorem halfKernel_symmetry_covariance (p : Parameters)
    (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (hne : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    (∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      halfKernel p h n W Y X = halfKernel p h n W X Y) ∧
    ∀ π : Equiv.Perm (Fin (n+1)), ∀ᵐ X ∂configLaw p.geometry (n+1),
      ∀ᵐ Y ∂configLaw p.geometry (n+1),
        halfKernel p h n W
            (SFLean.Full.W.THW079.permuteConfig π X)
            (SFLean.Full.W.THW079.permuteConfig π Y) =
          halfKernel p h n W X Y := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ / 2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  letI := SFLean.Full.W.THW079.configLaw_sigmaFinite p.geometry (n+1)
  let μ := configLaw p.geometry (n+1)
  let k : Config (n+1) → Config (n+1) → ℝ :=
    h.labelled (radius p) (n+1) W (p.T⁻¹ / 2)
  have hprodComplex : MemLp (fun z : Config (n+1) × Config (n+1) =>
      (k z.1 z.2 : ℂ)) 2 (μ.prod μ) :=
    SFLean.Full.W.RESID4.labelled_kernel_memLp_of_trace
      SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds
      p.geometry hp.1 h hres (radius p) (n+1) W (p.T⁻¹ / 2) hr (by omega) hW ht hne
  obtain ⟨a, v, ha, hdiv, hon, hclosure, _, hv, hkernel⟩ :=
    (hres.2 (radius p) (n+1) W hr (by omega) hW).2.2 hne
  have hpair (u w : Scalar p.geometry (n+1)) := (hkernel (p.T⁻¹ / 2) ht u w).2.2
  have hsym := SFLean.Full.W.RESID327.kernel_symmetry_of_heatPairings
    p.geometry (n+1) k a v (p.T⁻¹ / 2) hprodComplex hpair
  have hfamily : SFLean.Full.Contrib.RESID220.LabelledEigenfamily
      p.geometry (radius p) (n+1) W a v :=
    ⟨ha, hdiv, hon, hclosure, hv⟩
  have hcov := SFLean.Full.W.RESID327.kernel_covariance_of_heatPairings
    p.geometry (n+1) k a v (p.T⁻¹ / 2) hprodComplex hpair
    (SFLean.Full.W.RESID4.SpectralPermutationStatement_holds
      p.geometry hp.1 (radius p) (n+1) W hr (by omega) hW a v hfamily
      (p.T⁻¹ / 2) ht)
  have hsymReal : ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ, k Y X = k X Y := by
    filter_upwards [hsym] with z hz
    filter_upwards [hz] with Y hY
    exact Complex.ofReal_injective hY
  have hcovReal : ∀ π : Equiv.Perm (Fin (n+1)), ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
      k (SFLean.Full.W.THW079.permuteConfig π X)
          (SFLean.Full.W.THW079.permuteConfig π Y) = k X Y := by
    intro π
    filter_upwards [hcov π] with z hz
    filter_upwards [hz] with Y hY
    exact Complex.ofReal_injective hY
  constructor
  · filter_upwards [hsymReal] with X hX
    filter_upwards [hX] with Y hY
    simpa only [k, halfKernel] using hY
  · intro π
    filter_upwards [hcovReal π] with X hX
    filter_upwards [hX] with Y hY
    simpa only [k, halfKernel] using hY

private theorem oldLabel_row_covariance (p : Parameters) (hp : parametersValid p)
    (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (hne : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    ∀ π : Equiv.Perm (Fin n), ∀ᵐ X ∂configLaw p.geometry (n+1),
      rawRow p h n W (oldConfig π X) =
        oldPullback p.geometry π⁻¹ (rawRow p h n W X) := by
  let μ := configLaw p.geometry (n+1)
  have hrows := halfKernel_rows_memLp p hp h hres n W hW hne
  have ⟨hsym, hcov⟩ := halfKernel_symmetry_covariance p hp h hres n W hW hne
  intro π
  let ρ := SFLean.Full.W.ARM.fixZero n π
  have hcol := SFLean.Full.W.RESID326.columnBalance_of_symmetry_covariance
    (fun X Y : Config (n+1) => halfKernel p h n W X Y) hsym hcov
  have hpres : MeasurePreserving (oldConfig π) μ μ := oldConfig_preserving p.geometry π
  have hrowsπ : ∀ᵐ X ∂μ,
      MemLp (fun Y => (halfKernel p h n W (oldConfig π X) Y : ℂ)) 2 μ :=
    hpres.quasiMeasurePreserving.tendsto_ae.eventually hrows
  have hsymAt : ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
      halfKernel p h n W Y (oldConfig π X) = halfKernel p h n W (oldConfig π X) Y :=
    hpres.quasiMeasurePreserving.tendsto_ae.eventually hsym
  filter_upwards [hrows, hrowsπ, hsymAt, hcol ρ] with X hX hXπ hsX hcX
  apply Lp.ext
  have hrowComp := (oldConfig_preserving p.geometry π⁻¹).quasiMeasurePreserving.ae_eq_comp
    (rawRow_ae p h n W X hX)
  filter_upwards [rawRow_ae p h n W (oldConfig π X) hXπ,
    hsX, hcX, SFLean.Full.W.CCAL69.oldPullback_ae p.geometry π⁻¹
      (rawRow p h n W X), hrowComp] with Y hleft hsymY hcY hpull hrowY
  change (rawRow p h n W X : Config (n+1) → ℂ) (oldConfig π⁻¹ Y) =
    (halfKernel p h n W X (oldConfig π⁻¹ Y) : ℂ) at hrowY
  calc
    (rawRow p h n W (oldConfig π X) : Config (n+1) → ℂ) Y =
        (halfKernel p h n W (oldConfig π X) Y : ℂ) := hleft
    _ = (halfKernel p h n W Y (oldConfig π X) : ℂ) :=
      congrArg Complex.ofReal (Eq.symm hsymY)
    _ = (halfKernel p h n W X (oldConfig π⁻¹ Y) : ℂ) := congrArg Complex.ofReal hcY
    _ = (rawRow p h n W X : Config (n+1) → ℂ) (oldConfig π⁻¹ Y) :=
      Eq.symm hrowY
    _ = oldPullback p.geometry π⁻¹ (rawRow p h n W X) Y := hpull.symm

/-- All row, symmetry, and covariance clauses follow from the supplied
spectral resolution and the proved trace and permutation hubs. Kernel order
remains the explicit analytic premise. -/
theorem HalfKernelRowsStatement_of_nonnegativity
    (horder : SFLean.Full.Contrib.FRONT04.HalfKernelNonnegativityStatement) :
    SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement := by
  intro p hp h hres n W hW hne
  have hr := halfKernel_rows_memLp p hp h hres n W hW hne
  have ⟨hs, _⟩ := halfKernel_symmetry_covariance p hp h hres n W hW hne
  have hc := oldLabel_row_covariance p hp h hres n W hW hne
  refine ⟨hr, ?_, ?_, hc⟩
  · filter_upwards [hs] with X hX
    filter_upwards [hX] with Y hY
    exact hY.symm
  · exact horder p hp h hres n W hW hne

end SFLean.Full.W.FRONT04

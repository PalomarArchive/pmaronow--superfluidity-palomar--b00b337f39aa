module

public import SFLean.W.RESID326.Empty
public import SFLean.Full.Contrib.RESID326.KernelRows

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID326
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID326

/-- Joint transposition and simultaneous permutation covariance imply the
column law, with all representative equalities kept almost everywhere. -/
theorem columnBalance_of_symmetry_covariance {g : Geometry} {j : ℕ}
    (k : Config j → Config j → ℝ)
    (hs : ∀ᵐ X ∂configLaw g j, ∀ᵐ Z ∂configLaw g j, k Z X = k X Z)
    (hc : ∀ π : Equiv.Perm (Fin j), ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      k (THW079.permuteConfig π X) (THW079.permuteConfig π Y) = k X Y) :
    ∀ π : Equiv.Perm (Fin j), ∀ᵐ X ∂configLaw g j, ∀ᵐ Z ∂configLaw g j,
      k Z (fun i => X (π i)) = k X (fun i => Z (π⁻¹ i)) := by
  intro π
  have hsπ := (THW079.permuteConfig_preserving g π).quasiMeasurePreserving.tendsto_ae.eventually hs
  filter_upwards [hsπ, hc π] with X hsX hcX
  have hcπ := (THW079.permuteConfig_preserving g π⁻¹).quasiMeasurePreserving.tendsto_ae.eventually hcX
  filter_upwards [hsX, hcπ] with Z hsZ hcZ
  have hcancel : THW079.permuteConfig π (THW079.permuteConfig π⁻¹ Z) = Z := by
    funext i
    change Z (π⁻¹ (π i)) = Z i
    exact congrArg Z (π.symm_apply_apply i)
  rw [hcancel] at hcZ
  exact hsZ.trans hcZ

/-- The real column balance law identifies the actual L² column class. -/
theorem column_eq_pullback {g : Geometry} {h : HeatKernelData g}
    {r s : ℝ} {j : ℕ} {W : Point → ℝ}
    (X : Config j) (π : Equiv.Perm (Fin j)) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W s X Y : ℂ))
    (hc : ∀ᵐ Z ∂configLaw g j, h.labelled r j W s Z (fun i => X (π i)) =
      h.labelled r j W s X (fun i => Z (π⁻¹ i))) :
    (fun Z => (h.labelled r j W s Z (fun i => X (π i)) : ℂ))
      =ᵐ[configLaw g j] (THW079.permutationCLM g π⁻¹ f : Config j → ℂ) := by
  filter_upwards [hc, THW079.coe_permutationCLM g π⁻¹ f,
    (THW079.permuteConfig_preserving g π⁻¹).quasiMeasurePreserving.ae_eq_comp hf]
    with Z hZ hpZ hfZ
  exact (congrArg Complex.ofReal hZ).trans (hfZ.symm.trans hpZ.symm)

/-- Exact frozen leaf, conditional on two analytic row and column facts.
The empty labelled sector is proved directly from the supplied resolution. -/
theorem PermutationHalfSquareStatement_of_residuals
    (hr : LabelledRowSquareStatement) (hb : LabelledColumnBalanceStatement) :
    SFLean.Full.Contrib.RESID221.PermutationHalfSquareStatement := by
  intro g hg h hres hpos r j W t hrpos hj hW ht
  by_cases hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1
  · have hrows := hr g hg h hres hpos r j W (t/2) hrpos hj hW (half_pos ht) hn
    have hcols := hb g hg h hres hpos r j W (t/2) hrpos hj hW (half_pos ht) hn
    filter_upwards [hrows, ae_all_iff.mpr hcols] with X hX hcolsX
    exact permutation_half_square_of_row X
      (hX.toLp (fun Y => (h.labelled r j W (t/2) X Y : ℂ))) hX.coeFn_toLp
      (fun π => column_eq_pullback X π _ hX.coeFn_toLp (hcolsX π))
      (hpos r j W (t/2) hrpos hW (half_pos ht)).2
  · exact permutation_half_square_of_labelled_empty hres hrpos (by omega) hW ht hn

end SFLean.Full.W.RESID326

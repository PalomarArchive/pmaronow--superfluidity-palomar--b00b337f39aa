module

public import SFLean.W.SDX026.Adjoint
public import SFLean.W.SDX026.KernelBounds
public import SFLean.W.SDX026.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX026

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem ColorKernelExpansionStatement_holds (B : ColorGeometry X N C)
    {J : Assignment N C → Type*}
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (Lp ℂ 2 (B.law.restrict (colorAllowed B σ))) (J σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) (δ : ℝ)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ) :
    ColorKernelExpansionStatement B L K V δ k := by
  classical
  intro hfinite hB hV hδ hform hL hK hheat hk
  letI : SFinite B.law := hfinite
  refine ⟨expanded_kernel_memLp B hB k (fun σ => (hk σ).1), ?_⟩
  intro f
  let g : ColoredLabelled B := heat L δ (V f)
  have hrows (σ : Assignment N C) :=
    sector_row_expansion B hB V hV σ (heat (K σ) δ) k (hk σ) f
  filter_upwards [color_adjoint_formula B hB V hV g, ae_all_iff.mpr hrows]
    with x hx hrow
  have hsum : (fun y => (expandedColorKernel B k x y : ℂ) * f y) =
      (fun y => ∑ σ, (colorKernelTerm B k σ x y : ℂ) * f y) := by
    funext y
    rw [expanded_kernel_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [hsum]
  refine ⟨integrable_finsetSum Finset.univ (fun σ _ => (hrow σ).1), ?_⟩
  change V.adjoint g x = _
  rw [hx, integral_finsetSum Finset.univ (fun σ _ => (hrow σ).1)]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hg : g σ = heat (K σ) δ (V f σ) :=
    hheat hform hL hK δ hδ.le (V f) σ
  simpa only [hg] using (hrow σ).2

end SFLean.Full.W.SDX026

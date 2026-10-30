module

public import SFLean.Full.Contrib.ACAL44.Residuals
public import SFLean.W.THX002.KernelPair
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID04

open SFLean.Full.Thermal.Energy

theorem scalar_ensemble_memLp {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j)) :
    MemLp (fun Z => (v Z).1) 2 (configLaw g j) := by
  exact hv.of_le (continuous_fst.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun Z => norm_fst_le (v Z)))

theorem ensemble_joint_square_integrable {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    (hm : AEStronglyMeasurable (fun ZX : Config j × Config j => (v ZX.1).1 ZX.2)
      ((configLaw g j).prod (configLaw g j))) :
    Integrable (fun ZX : Config j × Config j => ‖(v ZX.1).1 ZX.2‖ ^ 2)
      ((configLaw g j).prod (configLaw g j)) := by
  have := THX002.configLaw_sigmaFinite g j
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  refine ⟨Filter.Eventually.of_forall (fun Z => THX002.scalar_norm_sq_integrable (v Z).1), ?_⟩
  change Integrable (fun Z => ∫ X, ‖‖(v Z).1 X‖ ^ 2‖ ∂configLaw g j)
    (configLaw g j)
  simp only [norm_pow, norm_norm, THW025.scalar_norm_sq_integral]
  exact (memLp_two_iff_integrable_sq_norm (scalar_ensemble_memLp hv).aestronglyMeasurable).mp
    (scalar_ensemble_memLp hv)

theorem ensemble_rows_memLp {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    (hm : AEStronglyMeasurable (fun ZX : Config j × Config j => (v ZX.1).1 ZX.2)
      ((configLaw g j).prod (configLaw g j))) :
    ∀ᵐ X ∂configLaw g j, MemLp (fun Z => (v Z).1 X) 2 (configLaw g j) := by
  have := THX002.configLaw_sigmaFinite g j
  filter_upwards [hm.prodMk_right, (ensemble_joint_square_integrable hv hm).prod_left_ae]
    with X hmX hX
  exact (memLp_two_iff_integrable_sq_norm hmX).mpr hX

theorem ensemble_product_integrable {g : Geometry} {j : ℕ}
    {v : Config j → Jet g j} (hv : MemLp v 2 (configLaw g j))
    (hm : AEStronglyMeasurable (fun ZX : Config j × Config j => (v ZX.1).1 ZX.2)
      ((configLaw g j).prod (configLaw g j))) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Integrable (fun Z => (v Z).1 X * star ((v Z).1 Y)) (configLaw g j) := by
  filter_upwards [ensemble_rows_memLp hv hm] with X hX
  filter_upwards [ensemble_rows_memLp hv hm] with Y hY
  exact hX.integrable_mul hY.star

end SFLean.Full.W.RESID04

module

public import SFLean.W.OPW010.Symmetrization
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.OPW010
open SFLean.Full.Operators

theorem physical_orthogonal_zero {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    {f : ContainerL2 N} (hf : f ∈ containerPhysical N U a)
    (ho : f ∈ (containerSpace N U a)ᗮ) : f = 0 := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hloc := (Lp.memLp f).locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ X ∂ambientLaw N, X ∈ containerAllowed N U a → f X = 0 := by
    apply ((containerGeometry N U a hU).1).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc.locallyIntegrableOn _)
    intro g hg hc hs
    obtain ⟨hLp, hmem⟩ := real_test_scalar_mem_carrier (symmetrize_smooth hg)
      (symmetrize_compact hc) (symmetrize_support hs hU) (symmetrize_invariant g)
    have hinner := ho _ hmem
    have hint : (∫ X, symmetrize g X • f X ∂ambientLaw N) = 0 := by
      rw [L2.inner_def] at hinner
      convert hinner using 1
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with X hX
      rw [hX, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]
    rw [integral_symmetrize hf.2 hg.continuous hc] at hint
    exact (smul_eq_zero.mp hint).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  apply Lp.ext
  have hz : f =ᵐ[ambientLaw N] (0 : Ambient N → ℂ) := by
    filter_upwards [hzero, hf.1] with X hX hY
    by_cases h : X ∈ containerAllowed N U a
    · exact hX h
    · exact hY h
  exact hz.trans (Lp.coeFn_zero ℂ 2 _).symm

theorem ContainerCarrierDensityStatement_holds :
    SFLean.Full.Operators.ContainerCarrierDensityStatement := by
  intro N U a hU
  apply Set.Subset.antisymm (carrier_subset_physical N U a hU)
  intro f hf
  obtain ⟨g, hg, h, hh, rfl⟩ := (containerSpace N U a).exists_add_mem_mem_orthogonal f
  have hphysicalg : g ∈ physicalSubmodule N U a := carrier_subset_physical N U a hU hg
  have hphysicalh : h ∈ containerPhysical N U a := by
    have hsub := (physicalSubmodule N U a).sub_mem hf hphysicalg
    change h ∈ physicalSubmodule N U a
    simpa only [add_sub_cancel_left] using hsub
  have hz := physical_orthogonal_zero hU hphysicalh hh
  change g + h ∈ containerSpace N U a
  rw [hz, add_zero]
  exact hg

end SFLean.Full.W.OPW010

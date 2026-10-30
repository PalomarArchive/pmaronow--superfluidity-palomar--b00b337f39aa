module

public import SFLean.Full.Contrib.CCAL68.Rows
public import SFLean.W.CCAL68.Projection
public import SFLean.W.RESID328.Support
public import SFLean.W.RESID325.Action
public import SFLean.W.THW019.FormLinearity
public import SFLean.W.THX002.Symmetry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT02
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL68
open SFLean.Full.W.THW018
open SFLean.Full.W.THX002

theorem inner_symmetrizeScalar_right_of_invariant (g : Geometry) (j : ℕ)
    (f v : Scalar g j)
    (hv : ∀ π : Equiv.Perm (Fin j), reindexScalar g j π v = v) :
    inner ℂ (symmetrizeScalar g j f) v = inner ℂ f v := by
  have hi (π : Equiv.Perm (Fin j)) :
      inner ℂ (reindexScalar g j π f) v = inner ℂ f v := by
    simpa only [hv π] using (reindexScalar g j π).inner_map_map f v
  have h := congrArg (fun u : Scalar g j => inner ℂ u v)
    (symmetrizeScalar_apply g j f)
  simp only [inner_smul_left, sum_inner, hi, Finset.sum_const,
    Finset.card_univ] at h
  have hc : (Fintype.card (Equiv.Perm (Fin j)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa [map_inv₀, ← Nat.cast_smul_eq_nsmul ℂ, hc] using h

theorem ProjectedHalfRowActionStatement_holds :
    SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement := by
  intro p h hp hr j hj W hW f hrep
  have hradius : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have hhalf : 0 < p.T⁻¹ / 2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  have hrow : ∀ᵐ X ∂configLaw p.geometry j,
      f X ∈ scalarCarrier p.geometry (radius p) j false := by
    by_cases hne : ∃ u ∈ formDomain p.geometry (radius p) j univ false,
        ‖u.1‖ = 1
    · exact SFLean.Full.W.RESID328.labelled_row_carrier hp.1 hr hradius hj hhalf hW
        hne f hrep
    · have hzero := (hr.2 (radius p) j W hradius hj hW).2.1 hne
        (p.T⁻¹ / 2) hhalf
      filter_upwards [hrep, hzero] with X hrepX hzeroX
      have hfzeroFun : (f X : Config j → ℂ) =ᵐ[configLaw p.geometry j] 0 := by
        filter_upwards [hrepX, hzeroX] with Y hy hz
        rw [hy, hz]
        simp
      have hfzero : f X =ᵐ[configLaw p.geometry j] (0 : Scalar p.geometry j) := by
        filter_upwards [hfzeroFun, Lp.coeFn_zero ℂ 2 (configLaw p.geometry j)]
          with Y hY h0
        rw [hY, h0]
      have hX : f X = 0 := Lp.ext hfzero
      rw [hX]
      apply (mem_carrierSubmodule p.geometry (radius p) j false (0 : Scalar p.geometry j)).mp
      exact carrierSubmodule p.geometry (radius p) j false |>.zero_mem
  have hcarrier : ∀ᵐ X ∂configLaw p.geometry j,
      symmetrizeScalar p.geometry j (f X) ∈ scalarCarrier p.geometry (radius p) j true := by
    filter_upwards [hrow] with X hX
    rw [scalarCarrier_eq_smooth_closure] at hX ⊢
    exact map_mem_closure (symmetrizeScalar p.geometry j).continuous hX
      (fun u hu => symmetrizeScalar_core p.geometry (radius p) j hu)
  refine ⟨hcarrier, ?_⟩
  intro E v hv
  by_cases hvzero : v.1 = 0
  · filter_upwards [Lp.coeFn_zero ℂ 2 (configLaw p.geometry j)] with X hX
    have hvX : v.1 X = 0 := by
      calc
        v.1 X = (0 : Scalar p.geometry j) X := congrArg (fun z : Scalar p.geometry j => z X) hvzero
        _ = 0 := by simpa only [Pi.zero_apply] using hX
    have hvinner : inner ℂ (symmetrizeScalar p.geometry j (f X)) v.1 = 0 := by
      simp [hvzero]
    rw [hvinner, hvX]
    simp
  · have hvnorm : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.mpr hvzero
    have hne : ∃ u ∈ formDomain p.geometry (radius p) j univ false, ‖u.1‖ = 1 := by
      refine ⟨(‖v.1‖⁻¹ : ℂ) • v,
        (SFLean.Full.W.THW019.formSubmodule p.geometry (radius p) j univ false).smul_mem _
          (SFLean.Full.W.THW019.formDomain_subset_labelled p.geometry (radius p) j univ true hv.1),
        ?_⟩
      simp only [Prod.smul_fst, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hvnorm]
    have hact := SFLean.Full.W.RESID325.labelled_eigenvector_action h hr
      hradius hj hW hhalf hv hne
    have hvsym (π : Equiv.Perm (Fin j)) : reindexScalar p.geometry j π v.1 = v.1 := by
      apply Lp.ext
      exact (reindexScalar_ae p.geometry j π v.1).trans
        (formDomain_scalar_permute hv.1 π)
    have hinner : ∀ᵐ X ∂configLaw p.geometry j,
        inner ℂ (f X) v.1 =
          (Real.exp (-(p.T⁻¹ / 2) * E) : ℂ) * v.1 X := by
      filter_upwards [hrep, hact] with X hrepX hactX
      have heq : (fun Y => inner ℂ (f X Y) (v.1 Y)) =ᵐ[configLaw p.geometry j]
          (fun Y => (h.labelled (radius p) j W (p.T⁻¹ / 2) X Y : ℂ) * v.1 Y) := by
        filter_upwards [hrepX] with Y hY
        rw [hY]
        simp [RCLike.inner_apply, mul_comm]
      calc
        inner ℂ (f X) v.1 = ∫ Y, inner ℂ (f X Y) (v.1 Y) ∂configLaw p.geometry j := by
          rw [L2.inner_def]
        _ = ∫ Y, (h.labelled (radius p) j W (p.T⁻¹ / 2) X Y : ℂ) * v.1 Y
            ∂configLaw p.geometry j := integral_congr_ae heq
        _ = (Real.exp (-(p.T⁻¹ / 2) * E) : ℂ) * v.1 X := hactX.2
    filter_upwards [hinner] with X hX
    rw [inner_symmetrizeScalar_right_of_invariant p.geometry j (f X) v.1 hvsym, hX]

end SFLean.Full.W.FRONT02

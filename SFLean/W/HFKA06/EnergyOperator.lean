module

public import SFLean.W.HFKA06.AbstractHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace SFLean.Full.W.HFKA06

open OAI.HardSphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def energyOperator (A : E →L[ℂ] F) (t : ℝ) : E →L[ℂ] E :=
  t⁻¹ • (A.adjoint.comp ((1 - regularHeat (A.comp A.adjoint) t).comp A))

theorem energyOperator_apply (A : E →L[ℂ] F) (t : ℝ) (u : E) :
    energyOperator A t u = t⁻¹ • A.adjoint (A u - regularHeat (A.comp A.adjoint) t (A u)) := rfl

theorem energyOperator_pair (A : E →L[ℂ] F) (t : ℝ) (u : E) :
    (inner ℂ u (energyOperator A t u)).re =
      t⁻¹ * (‖A u‖^2 - (inner ℂ (A u) (regularHeat (A.comp A.adjoint) t (A u))).re) := by
  rw [energyOperator_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right,
    A.adjoint_inner_right, inner_sub_right, Complex.real_smul, Complex.mul_re, Complex.sub_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 2
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (A u)).symm

variable [Nontrivial F]

theorem energyOperator_norm_le (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖energyOperator A t‖ ≤ 1 := by
  let : Algebra ℝ (F →L[ℂ] F) := Algebra.restrictScalars ℝ ℂ _
  let R := A.comp A.adjoint
  have hp : R.IsPositive := isPositive_self_comp_adjoint A
  have hn : ‖R‖ ≤ 1 := self_comp_adjoint_norm_le A hA
  let w : ℝ → ℝ := fun x => Real.sqrt (t⁻¹ * (1 - heatScalar t x))
  have hw : Continuous w := Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.sub (heatScalar_smooth t).continuous))
  let W : F →L[ℂ] F := cfc (p := IsSelfAdjoint) w R
  have hW : IsSelfAdjoint W := IsSelfAdjoint.cfc
  have hsq (x : ℝ) (hx : x ∈ spectrum ℝ R) :
      (w x)^2 = t⁻¹ * (1 - heatScalar t x) := by
    apply Real.sq_sqrt
    have hs := positive_contraction_spectrum hp hn hx
    have hh : heatScalar t x ≤ 1 := by
      rcases eq_or_lt_of_le hs.1 with hz | hx0
      · rw [← hz, heatScalar_zero]
        norm_num
      · rw [heatScalar_eq_exp ht hx0]
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
          (sub_nonneg.mpr ((one_le_inv₀ hx0).mpr hs.2))
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hh)
  have hWW : W * W = t⁻¹ • (1 - regularHeat R t) := by
    rw [← cfc_mul w w R hw.continuousOn hw.continuousOn]
    calc
      _ = cfc (p := IsSelfAdjoint) (fun x => t⁻¹ * (1 - heatScalar t x)) R :=
        cfc_congr (fun x hx => by simpa only [← sq] using hsq x hx)
      _ = _ := by
        rw [cfc_const_mul t⁻¹ (fun x => 1 - heatScalar t x) R
          (continuous_const.sub (heatScalar_smooth t).continuous).continuousOn,
          cfc_sub (fun _ : ℝ => 1) (heatScalar t) R continuousOn_const
            (heatScalar_smooth t).continuous.continuousOn,
          cfc_const 1 R hp.isSelfAdjoint, regularHeat_pos R ht]
        simp only [Algebra.algebraMap_eq_smul_one, one_smul]
  have hWRW : W * R * W = generatorOperator R t := by
    calc
      _ = W * cfc (p := IsSelfAdjoint) (fun x : ℝ => x) R * W := by
        rw [cfc_id' ℝ R hp.isSelfAdjoint]
      _ = cfc (p := IsSelfAdjoint) (fun x : ℝ => w x * x * w x) R := by
        rw [← cfc_mul w (fun x : ℝ => x) R hw.continuousOn continuous_id.continuousOn,
          ← cfc_mul (fun x : ℝ => w x * x) w R
            (hw.mul continuous_id).continuousOn hw.continuousOn]
      _ = generatorOperator R t := by
        apply cfc_congr
        intro x hx
        change w x * x * w x = generatorScalar t x
        rw [show w x * x * w x = x * (w x)^2 by ring, hsq x hx]
        dsimp [generatorScalar]
        ring
  let T : E →L[ℂ] F := W.comp A
  have hTT : T.comp T.adjoint = generatorOperator R t := by
    dsimp only [T]
    rw [adjoint_comp, hW.adjoint_eq]
    exact hWRW
  have hBT : energyOperator A t = T.adjoint.comp T := by
    dsimp only [T]
    rw [adjoint_comp, hW.adjoint_eq]
    ext u
    have he := congrArg (fun B : F →L[ℂ] F => A.adjoint (B (A u))) hWW
    simpa only [energyOperator_apply, comp_apply, mul_apply_eq_comp, smul_apply,
      sub_apply, one_apply_eq_self, map_smul_of_tower, R] using he.symm
  rw [hBT, norm_adjoint_comp_self]
  have hh : ‖T.comp T.adjoint‖ = ‖T‖ * ‖T‖ := by
    calc
      _ = ‖T.adjoint.adjoint.comp T.adjoint‖ := by rw [adjoint_adjoint]
      _ = ‖T.adjoint‖ * ‖T.adjoint‖ := norm_adjoint_comp_self _
      _ = _ := by rw [adjoint.norm_map]
  rw [← hh, hTT]
  exact generatorOperator_norm_le hp hn ht

end SFLean.Full.W.HFKA06

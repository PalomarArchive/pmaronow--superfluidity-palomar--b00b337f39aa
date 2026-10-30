module

public import SFLean.W.CRM14.Kernel
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM14
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

theorem oldKernel_nonneg (U : Set Point) (r : ℝ) (n : ℕ) (t : ℝ)
    (X Y : Config (n+1)) : 0 ≤ oldKernel U r n t X Y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => nativeKernel_nonneg _ _ _ _ _ _)

theorem oldKernel_invariant (U : Set Point) (r : ℝ) (n : ℕ) (t : ℝ)
    (X Y : Config (n+1)) (π : Equiv.Perm (Fin n)) :
    oldKernel U r n t X (oldPermute n π Y) = oldKernel U r n t X Y := by
  simp only [oldKernel, oldPermute_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π)
    (fun σ => nativeKernel U r (n+1) t X (oldPermute n σ Y))

theorem nativeKernel_old_permute (U : Set Point) (hU : IsOpen U) (r : ℝ)
    (n : ℕ) (t : ℝ) (X Y : Config (n+1)) (π : Equiv.Perm (Fin n)) :
    nativeKernel U r (n+1) t X (oldPermute n π Y) =
      nativeKernel U r (n+1) t Y (oldPermute n π.symm X) := by
  have h := nativeKernel_permute U hU r (n+1) t (SFLean.Full.W.ARM.fixZero n π)
    (oldPermute n π.symm X) Y
  change nativeKernel U r (n+1) t
    (oldPermute n π (oldPermute n π.symm X)) (oldPermute n π Y) = _ at h
  rw [oldPermute_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, oldPermute_one] at h
  exact h.trans (nativeKernel_symm U hU r (n+1) t _ _)

theorem oldKernel_symm (U : Set Point) (hU : IsOpen U) (r : ℝ) (n : ℕ) (t : ℝ)
    (X Y : Config (n+1)) : oldKernel U r n t X Y = oldKernel U r n t Y X := by
  unfold oldKernel
  congr 1
  exact Fintype.sum_equiv (Equiv.symmEquiv (Fin n) (Fin n)) _ _
    (fun π => nativeKernel_old_permute U hU r n t X Y π)

def oldPermuteEquiv (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Config (n+1) ≃ᵐ Config (n+1) where
  toFun := oldPermute n π
  invFun := oldPermute n π.symm
  left_inv := fun X => by
    rw [oldPermute_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, oldPermute_one]
  right_inv := fun X => by
    rw [oldPermute_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, oldPermute_one]
  measurable_toFun := (oldPermute_preserving (.container univ) n π).measurable
  measurable_invFun := (oldPermute_preserving (.container univ) n π.symm).measurable

theorem oldKernel_square_integral (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) :
    (∫ Y, oldKernel U r n t X Y ^ 2 ∂configLaw (.container U) (n+1)) =
      (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        ∫ Y, nativeKernel U r (n+1) t X Y *
          nativeKernel U r (n+1) t Y (oldPermute n π X)
          ∂configLaw (.container U) (n+1) := by
  classical
  let μ := configLaw (.container U) (n+1)
  let k := nativeKernel U r (n+1) t
  let a := oldKernel U r n t
  have hk : MemLp (k X) 2 μ := nativeKernel_memLp hb U hU r (n+1) t hr ht X
  have ha : MemLp (a X) 2 μ := oldKernel_memLp hb U hU r n t hr ht X
  have hπ (π : Equiv.Perm (Fin n)) :
      Integrable (fun Y => k X (oldPermute n π Y) * a X Y) μ :=
    (hk.comp_measurePreserving (oldPermute_preserving (.container U) n π)).integrable_mul ha
  have hσ (π : Equiv.Perm (Fin n)) :
      Integrable (fun Y => k X Y * k Y (oldPermute n π X)) μ := by
    have h := hk.integrable_mul
      (nativeKernel_memLp hb U hU r (n+1) t hr ht (oldPermute n π X))
    exact h.congr (Eventually.of_forall fun Y => by
      change k X Y * k (oldPermute n π X) Y = _
      rw [show k (oldPermute n π X) Y = k Y (oldPermute n π X) from
        nativeKernel_symm U hU.1.1 r (n+1) t _ _])
  have hcomp (π : Equiv.Perm (Fin n)) :
      (∫ Y, k X (oldPermute n π Y) * a X Y ∂μ) = ∫ Y, k X Y * a X Y ∂μ := by
    calc
      _ = ∫ Y, k X (oldPermute n π Y) * a X (oldPermute n π Y) ∂μ := by
        simp only [a, oldKernel_invariant]
      _ = _ := (oldPermute_preserving (.container U) n π).integral_comp'
        (f := oldPermuteEquiv n π) (fun Y => k X Y * a X Y)
  calc
    _ = ∫ Y, (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), k X (oldPermute n π Y) * a X Y ∂μ := by
      congr 1
      funext Y
      change a X Y ^ 2 = _
      rw [pow_two]
      conv_lhs => lhs; unfold a oldKernel
      rw [mul_assoc, Finset.sum_mul]
    _ = (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), ∫ Y, k X (oldPermute n π Y) * a X Y ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun π _ => hπ π)]
    _ = ∫ Y, k X Y * a X Y ∂μ := by
      simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
    _ = ∫ Y, (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        k X Y * k Y (oldPermute n π X) ∂μ := by
      congr 1
      funext Y
      rw [show a X Y = oldKernel U r n t Y X from oldKernel_symm U hU.1.1 r n t X Y]
      change k X Y * ((n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), k Y (oldPermute n π X)) = _
      rw [← mul_assoc, mul_comm (k X Y) ((n.factorial : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun π _ => hσ π)]

theorem oldRow_norm_square (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) :
    ENNReal.ofReal (‖oldRow hb U hU r n t hr ht X‖ ^ 2) =
      ∫⁻ Y, ENNReal.ofReal (oldKernel U r n t X Y ^ 2)
        ∂configLaw (.container U) (n+1) := by
  rw [oldRow, ← SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm]
  apply lintegral_congr
  intro Y
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem splitKernel_nonneg (U : Set Point) (r : ℝ) (j : ℕ) (β : ℝ)
    (X Y : Config j) :
    0 ≤ splitKernel (.container U) (zeroKernel (.container U)) r j (fun _ => 0) β X Y :=
  integral_nonneg fun Z => mul_nonneg
    (nativeKernel_nonneg U r j (β/2) X Z) (nativeKernel_nonneg U r j (β/2) Z Y)

theorem oldRow_norm_split (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (β : ℝ)
    (hr : 0 < r) (hβ : 0 < β) (X : Config (n+1)) :
    ENNReal.ofReal (‖oldRow hb U hU r n (β/2) hr (half_pos hβ) X‖ ^ 2) =
      ENNReal.ofReal ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n),
        ENNReal.ofReal (splitKernel (.container U) (zeroKernel (.container U))
          r (n+1) (fun _ => 0) β X (oldPermute n π X)) := by
  rw [oldRow_norm_square, ← ofReal_integral_eq_lintegral_ofReal
    (oldKernel_memLp hb U hU r n (β/2) hr (half_pos hβ) X).integrable_sq
    (Eventually.of_forall fun Y => sq_nonneg _),
    oldKernel_square_integral hb U hU r n (β/2) hr (half_pos hβ) X,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  congr 1
  exact ENNReal.ofReal_sum_of_nonneg fun π _ =>
    splitKernel_nonneg U r (n+1) β X (oldPermute n π X)

theorem split_diagonal_measurable (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (β : ℝ)
    (hr : 0 < r) (hβ : 0 < β) (π : Equiv.Perm (Fin n)) :
    Measurable (fun X => splitKernel (.container U) (zeroKernel (.container U))
      r (n+1) (fun _ => 0) β X (oldPermute n π X)) := by
  let := SFLean.Full.W.THW018.pointLaw_sigmaFinite (.container U)
  let : SigmaFinite (configLaw (.container U) (n+1)) := by unfold configLaw; infer_instance
  have hm := (hb U hU r (n+1) (β/2) hr (half_pos hβ)).2.1
  have hp : Measurable (fun z : Config (n+1) × Config (n+1) =>
      (z.2, oldPermute n π z.1)) :=
    measurable_snd.prodMk ((oldPermute_preserving (.container U) n π).measurable.comp
      measurable_fst)
  exact (hm.mul (hm.comp hp)).stronglyMeasurable.integral_prod_right'.measurable

theorem fixedTrace_eq_row_norm (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (p : Parameters) (hp : p.geometry = .container U)
    (hr : 0 < radius p) (hT : 0 < p.T) (n : ℕ) :
    fixedTrace p (n+1) (by omega) =
      ∫⁻ X, ENNReal.ofReal
        (‖oldRow hb U hU (radius p) n (p.T⁻¹/2) hr (half_pos (inv_pos.mpr hT)) X‖ ^ 2)
        ∂configLaw (.container U) (n+1) := by
  simp only [fixedTrace, Nat.add_sub_cancel_right, hp]
  have he (X Y : Config (n+1)) :
      splitKernel p.geometry (zeroKernel p.geometry) (radius p) (n+1) (fun _ => 0) p.T⁻¹ X Y =
      splitKernel (.container U) (zeroKernel (.container U))
        (radius p) (n+1) (fun _ => 0) p.T⁻¹ X Y := by
    simp only [splitKernel, zeroKernel, hp]
  simp_rw [he]
  symm
  simp_rw [oldRow_norm_split hb U hU (radius p) n p.T⁻¹ hr (inv_pos.mpr hT),
    oldPermute_eq_fixNew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_finsetSum
  intro π _
  simpa only [oldPermute_eq_fixNew] using
    (split_diagonal_measurable hb U hU (radius p) n p.T⁻¹ hr (inv_pos.mpr hT) π).ennreal_ofReal

end SFLean.Full.W.CRM14

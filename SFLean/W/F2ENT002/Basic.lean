module

public import SFLean.Full.Fix2.ENT.Approximation
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SFLean.Full.W.F2ENT002
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder Classical
open Filter ContinuousLinearMap InnerProductSpace

def coordinateInclusion {X Y : Type*} (f : X → Y) (hf : Function.Injective f) :
    Hilbert X →ₗᵢ[ℂ] Hilbert Y :=
  ((coordinateBasis Y).orthonormal.comp f hf).orthogonalFamily.linearIsometry

@[simp] theorem coordinateInclusion_basis {X Y : Type*} (f : X → Y)
    (hf : Function.Injective f) (i : X) :
    coordinateInclusion f hf (coordinateBasis X i) = coordinateBasis Y (f i) := by
  classical
  change ((coordinateBasis Y).orthonormal.comp f hf).orthogonalFamily.linearIsometry
    (lp.single 2 i 1) = _
  simp [OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply]

theorem operator_ext_basis {X Y : Type*} {T S : Hilbert X →L[ℂ] Hilbert Y}
    (h : ∀ i, T (coordinateBasis X i) = S (coordinateBasis X i)) : T = S := by
  apply ContinuousLinearMap.ext
  intro x
  have ht := T.hasSum ((coordinateBasis X).hasSum_repr x)
  have hs := S.hasSum ((coordinateBasis X).hasSum_repr x)
  apply HasSum.unique _ hs
  simpa only [map_smul, h] using ht

theorem operator_ext_coeff {X Y : Type*} {T S : Hilbert X →L[ℂ] Hilbert Y}
    (h : ∀ i j, inner ℂ (coordinateBasis Y i) (T (coordinateBasis X j)) =
      inner ℂ (coordinateBasis Y i) (S (coordinateBasis X j))) : T = S := by
  apply operator_ext_basis
  intro j
  apply lp.ext
  funext i
  have hh := h i j
  rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply] at hh
  exact hh

@[simp] theorem projection_adjoint {X : Type*} (s : Finset X) :
    (coordinateProjection s).adjoint = coordinateProjection s := by
  classical
  simp [coordinateProjection]

@[simp] theorem projection_basis {X : Type*} (s : Finset X) (i : X) :
    coordinateProjection s (coordinateBasis X i) =
      if i ∈ s then coordinateBasis X i else 0 := by
  classical
  simp [coordinateProjection, rankOne_apply,
    orthonormal_iff_ite.mp (coordinateBasis X).orthonormal]

theorem projection_apply {X : Type*} (s : Finset X) (x : Hilbert X) :
    coordinateProjection s x = ∑ i ∈ s,
      inner ℂ (coordinateBasis X i) x • coordinateBasis X i := by
  simp [coordinateProjection, rankOne_apply]

theorem projection_norm_sq {X : Type*} (s : Finset X) (x : Hilbert X) :
    ‖coordinateProjection s x‖ ^ 2 =
      ∑ i ∈ s, ‖inner ℂ (coordinateBasis X i) x‖ ^ 2 := by
  classical
  rw [← (Vendor.QuantumTrace.basis_hasSum_norm_sq (coordinateBasis X)
    (coordinateProjection s x)).tsum_eq]
  have hi (i : X) : inner ℂ (coordinateBasis X i) (coordinateProjection s x) =
      if i ∈ s then inner ℂ (coordinateBasis X i) x else 0 := by
    rw [← adjoint_inner_left, projection_adjoint]
    change inner ℂ (coordinateProjection s (coordinateBasis X i)) x = _
    rw [projection_basis]
    split_ifs <;> simp
  simp only [hi, apply_ite, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [tsum_eq_sum (s := s) (fun i hi => if_neg hi)]
  exact Finset.sum_congr rfl (fun i hi => if_pos hi)

theorem projection_norm_le {X : Type*} (s : Finset X) : ‖coordinateProjection s‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  simp only [one_mul]
  have h := (coordinateBasis X).orthonormal.sum_inner_products_le x (s := s)
  rw [← projection_norm_sq] at h
  nlinarith [norm_nonneg (coordinateProjection s x), norm_nonneg x]

theorem positive_basis_norm_summable {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis I ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : Summable (diagonal b T)) : Summable (fun i => ‖T (b i)‖ ^ 2) := by
  let R := CFC.sqrt T
  have he (x : E) : R (R x) = T x := by
    simpa [R, pow_two] using congrArg (fun U : E →L[ℂ] E => U x)
      (CFC.sq_sqrt T (nonneg_iff_isPositive.mpr hp))
  have hm := ht.mul_left (‖R‖ ^ 2)
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ hm
  intro i
  rw [diagonal, Vendor.QuantumTrace.sqrt_inner_eq hp, ← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2).trans_eq (mul_pow _ _ _)

theorem basisApprox_eq_mul_projection {X : Type*} (T : Operator X) (s : Finset X) :
    Vendor.QuantumTrace.basisApprox (coordinateBasis X) T s = T * coordinateProjection s := by
  apply operator_ext_basis
  intro i
  rw [Vendor.QuantumTrace.basisApprox_apply_basis, ContinuousLinearMap.mul_apply, projection_basis]
  split_ifs <;> simp

theorem right_projection_limit {X : Type*} {T : Operator X}
    (hp : T.IsPositive) (ht : Summable (diagonal (coordinateBasis X) T))
    (s : ℕ → Finset X) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => ‖T - T * coordinateProjection (s n)‖) atTop (𝓝 0) := by
  have hh := positive_basis_norm_summable (coordinateBasis X) hp ht
  have hz : Tendsto (fun n => Real.sqrt
      ((∑' i, ‖T (coordinateBasis X i)‖ ^ 2) -
        ∑ i ∈ s n, ‖T (coordinateBasis X i)‖ ^ 2)) atTop (𝓝 0) := by
    have hz' : Tendsto (fun n => (∑' i, ‖T (coordinateBasis X i)‖ ^ 2) -
        ∑ i ∈ s n, ‖T (coordinateBasis X i)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      convert! (tendsto_const_nhds (x := ∑' i, ‖T (coordinateBasis X i)‖ ^ 2)).sub
        (hh.hasSum.comp hs) using 1 <;> simp [Function.comp_def]
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hz'
  apply squeeze_zero (fun _ => norm_nonneg _) _ hz
  intro n
  rw [← basisApprox_eq_mul_projection]
  exact Vendor.QuantumTrace.basisApprox_norm_sub_le _ _ hh.hasSum _

theorem projection_truncate_bound {X : Type*} (T : Operator X) (s : Finset X)
    (hp : T.IsPositive) :
    ‖coordinateProjection s * T * coordinateProjection s - T‖ ≤
      2 * ‖T - T * coordinateProjection s‖ := by
  let P := coordinateProjection s
  have hleft : ‖T - P * T‖ = ‖T - T * P‖ := by
    rw [← adjoint.norm_map (T - P * T)]
    simp only [map_sub, adjoint_comp, ContinuousLinearMap.mul_def, hp.isSymmetric.clm_adjoint_eq, projection_adjoint, P]
  have he : P * T * P - T = -(T - P * T) - P * (T - T * P) := by
    rw [mul_sub, ← mul_assoc]
    abel
  rw [he]
  calc
    _ ≤ ‖T - P * T‖ + ‖P * (T - T * P)‖ := by simpa only [norm_neg] using norm_sub_le (-(T - P*T)) (P*(T-T*P))
    _ ≤ ‖T - T * P‖ + ‖T - T * P‖ := by
      rw [hleft]
      have hb : ‖P * (T - T * P)‖ ≤ ‖P‖ * ‖T - T * P‖ :=
        P.opNorm_comp_le (T - T * P)
      exact add_le_add_right (hb.trans
        (mul_le_of_le_one_left (norm_nonneg _) (projection_norm_le s))) _
    _ = _ := by ring

theorem projection_truncate_limit {X : Type*} {T : Operator X}
    (hp : T.IsPositive) (ht : Summable (diagonal (coordinateBasis X) T))
    (s : ℕ → Finset X) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => coordinateProjection (s n) * T * coordinateProjection (s n))
      atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => projection_truncate_bound T (s n) hp)
    (by simpa using (right_projection_limit hp ht s hs).const_mul 2)

end
end SFLean.Full.W.F2ENT002

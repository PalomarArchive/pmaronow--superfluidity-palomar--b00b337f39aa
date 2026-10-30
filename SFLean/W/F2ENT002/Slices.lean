module

public import SFLean.W.F2ENT002.Basic

@[expose] public section

namespace SFLean.Full.W.F2ENT002
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder Classical
open Filter ContinuousLinearMap InnerProductSpace

variable {X Y Z : Type*}

def sliceInclusion (e : Y ≃ X × Z) (z : Z) : Hilbert X →ₗᵢ[ℂ] Hilbert Y :=
  coordinateInclusion (fun i => e.symm (i,z)) (by
    intro i j h
    exact (Prod.mk.inj (e.symm.injective h)).1)

def sliceOperator (e : Y ≃ X × Z) (T : Operator Y) (z : Z) : Operator X :=
  (sliceInclusion e z).toContinuousLinearMap.adjoint ∘L T ∘L
    (sliceInclusion e z).toContinuousLinearMap

@[simp] theorem sliceInclusion_basis (e : Y ≃ X × Z) (z : Z) (i : X) :
    sliceInclusion e z (coordinateBasis X i) = coordinateBasis Y (e.symm (i,z)) :=
  coordinateInclusion_basis _ _ _

@[simp] theorem sliceOperator_coeff (e : Y ≃ X × Z) (T : Operator Y) (z : Z) (i j : X) :
    inner ℂ (coordinateBasis X i) (sliceOperator e T z (coordinateBasis X j)) =
      inner ℂ (coordinateBasis Y (e.symm (i,z)))
        (T (coordinateBasis Y (e.symm (j,z)))) := by
  simp [sliceOperator, adjoint_inner_right]

theorem sliceOperator_positive (e : Y ≃ X × Z) {T : Operator Y} (hp : T.IsPositive) (z : Z) :
    (sliceOperator e T z).IsPositive :=
  hp.adjoint_conj (sliceInclusion e z).toContinuousLinearMap

theorem slice_diagonal_summable (e : Y ≃ X × Z) {T : Operator Y}
    (ht : Summable (diagonal (coordinateBasis Y) T)) :
    Summable (fun p : Z × X => diagonal (coordinateBasis X) (sliceOperator e T p.1) p.2) := by
  have he : Function.Injective (fun p : Z × X => e.symm (p.2,p.1)) :=
    e.symm.injective.comp (Equiv.prodComm Z X).injective
  simpa only [diagonal, sliceOperator_coeff, Function.comp_def] using ht.comp_injective he

theorem sliceOperator_summable_norm (e : Y ≃ X × Z) {T : Operator Y}
    (hp : T.IsPositive) (ht : Summable (diagonal (coordinateBasis Y) T)) :
    Summable (fun z => ‖sliceOperator e T z‖) := by
  have hs := slice_diagonal_summable e ht
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs.prod
  intro z
  exact Vendor.QuantumTrace.norm_le_trace (coordinateBasis X)
    (sliceOperator_positive e hp z) (hs.prod_factor z).hasSum

theorem marginal_eq_tsum_slices (e : Y ≃ X × Z) {T : Operator Y} {S : Operator X}
    (hp : T.IsPositive) (ht : Summable (diagonal (coordinateBasis Y) T))
    (hc : Marginal e T S) : S = ∑' z, sliceOperator e T z := by
  apply operator_ext_coeff
  intro i j
  rw [hc]
  have hs := (sliceOperator_summable_norm e hp ht).of_norm
  have he := ((apply ℂ (Hilbert X) (coordinateBasis X j)).hasSum hs.hasSum).mapL
    (innerSL ℂ (coordinateBasis X i))
  simpa only [innerSL_apply_apply, apply_apply, sliceOperator_coeff] using he.tsum_eq

theorem moving_truncate_bound {X : Type*} (R S : Operator X) (s : Finset X) :
    ‖coordinateProjection s * R * coordinateProjection s - S‖ ≤
      ‖R - S‖ + ‖coordinateProjection s * S * coordinateProjection s - S‖ := by
  let P := coordinateProjection s
  have he : P * R * P - S = P * (R-S) * P + (P*S*P-S) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  have h1 : ‖P * (R-S)‖ ≤ ‖R-S‖ :=
    (P.opNorm_comp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (projection_norm_le s))
  exact ((P * (R-S)).opNorm_comp_le P).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (projection_norm_le s)).trans h1)

theorem moving_truncate_limit {X : Type*} (R : ℕ → Operator X) {S : Operator X}
    (hp : S.IsPositive) (ht : Summable (diagonal (coordinateBasis X) S))
    (hR : Tendsto R atTop (𝓝 S)) (s : ℕ → Finset X) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => coordinateProjection (s n) * R n * coordinateProjection (s n))
      atTop (𝓝 S) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hR)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (projection_truncate_limit hp ht s hs)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => moving_truncate_bound (R n) S (s n))
    (by simpa only [add_zero] using h1.add h2)

theorem marginal_cutoff_limit (e : Y ≃ X × Z) {T : Operator Y} {S : Operator X}
    (hp : T.IsPositive) (ht : Summable (diagonal (coordinateBasis Y) T))
    (hS : Density (coordinateBasis X) S) (hc : Marginal e T S)
    (s : ℕ → Finset X) (r : ℕ → Finset Z)
    (hs : Tendsto s atTop atTop) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => coordinateProjection (s n) *
      (∑ z ∈ r n, sliceOperator e T z) * coordinateProjection (s n)) atTop (𝓝 S) := by
  apply moving_truncate_limit _ hS.1 hS.2.summable _ s hs
  rw [marginal_eq_tsum_slices e hp ht hc]
  exact (sliceOperator_summable_norm e hp ht).of_norm.hasSum.comp hr

end
end SFLean.Full.W.F2ENT002

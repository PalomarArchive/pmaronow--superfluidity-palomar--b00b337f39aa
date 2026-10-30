module

public import SFLean.Full.Thermal.Sandwich.Colors

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.SDX004

variable {G E : Type*} [Fintype G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def groupAverage (R : G → E →ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, (R g).toContinuousLinearMap

theorem groupAverage_apply (R : G → E →ₗᵢ[ℂ] E) (f : E) :
    groupAverage R f = (Fintype.card G : ℂ)⁻¹ • ∑ g, R g f := by
  simp [groupAverage]

theorem groupAverage_properties [Group G] (R : G → E →ₗᵢ[ℂ] E)
    (h1 : ∀ f, R 1 f = f)
    (hmul : ∀ g h f, R g (R h f) = R (g * h) f) :
    (groupAverage R).IsSymmetric ∧ groupAverage R * groupAverage R = groupAverage R := by
  classical
  have hinv (g : G) (f : E) : R g (R g⁻¹ f) = f := by
    rw [hmul, mul_inv_cancel, h1]
  have hinner (g : G) (f k : E) : inner ℂ (R g f) k = inner ℂ f (R g⁻¹ k) := by
    calc
      _ = inner ℂ (R g f) (R g (R g⁻¹ k)) := congrArg (inner ℂ (R g f)) (hinv g k).symm
      _ = _ := (R g).inner_map_map f (R g⁻¹ k)
  have hfix (g : G) (f : E) : R g (groupAverage R f) = groupAverage R f := by
    simp only [groupAverage_apply, map_smul, map_sum, hmul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  constructor
  · intro f k
    change inner ℂ (groupAverage R f) k = inner ℂ f (groupAverage R k)
    simp only [groupAverage_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      hinner, map_inv₀, map_natCast]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
  · ext f
    change groupAverage R (groupAverage R f) = groupAverage R f
    conv_lhs => rw [groupAverage_apply]
    simp only [hfix, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero

end SFLean.Full.W.SDX004

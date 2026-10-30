module

public import SFLean.W.LTX032.Mesh

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX032
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem density_power_identity {d : ℝ} (hd : 0 < d) :
    d^(1/4 : ℝ) = d*Real.sqrt d⁻¹*d^(-1/4 : ℝ) := by
  calc
    d^(1/4 : ℝ) = d^((1 : ℝ)+(-1/2)+(-1/4)) := by norm_num
    _ = d^(1 : ℝ)*d^(-1/2 : ℝ)*d^(-1/4 : ℝ) := by
      rw [Real.rpow_add hd, Real.rpow_add hd]
    _ = d*Real.sqrt d⁻¹*d^(-1/4 : ℝ) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow]
      norm_num

theorem collision_coefficient_bound {p : SlabParams} (hs : standing p)
    {C : ℝ} (hC : 0 < C) :
    (C*r p^3*D p^(1/4 : ℝ)/p.t.val^(3/2 : ℝ)) *
        (3*Real.sqrt 2/((p.t.val/mt p)*Real.sqrt (D p)⁻¹)) ≤
      (12*Real.sqrt 2*C)*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ) := by
  obtain ⟨hd, ha, hr, hm⟩ := scales_positive hs
  have ht := p.t.property
  have hτ : 0 < p.t.val/(mt p : ℝ) := div_pos ht (Nat.cast_pos.mpr hm)
  have hτlower : r p^2/2 ≤ p.t.val/(mt p : ℝ) := hs.2.2.2.2.2.2.2.1.1
  have hcube : r p^3/(p.t.val/mt p) ≤ 2*r p := by
    apply (div_le_iff₀ hτ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hτlower hr.le]
  have hfactor : 0 ≤ 3*Real.sqrt 2*C*p.t.val^(-3/2 : ℝ)*
      (D p^(1/4 : ℝ)/Real.sqrt (D p)⁻¹) := by positivity
  have hpow : r p*D p^(1/4 : ℝ)/Real.sqrt (D p)⁻¹ =
      p.α*D p^(-1/4 : ℝ) := by
    rw [density_power_identity hd]
    dsimp [r]
    field_simp
  calc
    (C*r p^3*D p^(1/4 : ℝ)/p.t.val^(3/2 : ℝ)) *
        (3*Real.sqrt 2/((p.t.val/mt p)*Real.sqrt (D p)⁻¹)) =
        (3*Real.sqrt 2*C*p.t.val^(-3/2 : ℝ)*
          (D p^(1/4 : ℝ)/Real.sqrt (D p)⁻¹)) * (r p^3/(p.t.val/mt p)) := by
      rw [show (-3/2 : ℝ) = -(3/2 : ℝ) by ring, Real.rpow_neg ht.le]
      ring
    _ ≤ (3*Real.sqrt 2*C*p.t.val^(-3/2 : ℝ)*
          (D p^(1/4 : ℝ)/Real.sqrt (D p)⁻¹)) * (2*r p) :=
      mul_le_mul_of_nonneg_left hcube hfactor
    _ = (6*Real.sqrt 2*C*p.t.val^(-3/2 : ℝ)) * (p.α*D p^(-1/4 : ℝ)) := by
      calc
        _ = (6*Real.sqrt 2*C*p.t.val^(-3/2 : ℝ)) *
            (r p*D p^(1/4 : ℝ)/Real.sqrt (D p)⁻¹) := by ring
        _ = _ := by rw [hpow]
    _ ≤ (6*Real.sqrt 2*C*p.t.val^(-3/2 : ℝ)) *
        ((2*p.sc.α0)*D p^(-1/4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_right hs.2.2.2.2.1.2 (by positivity)
      · positivity
    _ = (12*Real.sqrt 2*C)*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ) := by ring

theorem interval_bound_sum {p : SlabParams} (hs : standing p)
    {C : ℝ} (hC : 0 < C) (htail : MeshTailStatement) (S : Finset ℕ)
    (hS : ∀ q ∈ S, ⌈(D p)⁻¹/(2*(p.t.val/mt p))⌉₊ ≤ q) :
    (∑ q ∈ S, ENNReal.ofReal (C*r p^3*D p^(1/4 : ℝ) /
        (p.t.val^(3/2 : ℝ)*((q : ℝ)*p.t.val/mt p)^(3/2 : ℝ)))) ≤
      ENNReal.ofReal ((12*Real.sqrt 2*C)*p.sc.α0*
        p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ)) := by
  obtain ⟨hd, _, hr, hm⟩ := scales_positive hs
  have ht := p.t.property
  have hτ : 0 < p.t.val/(mt p : ℝ) := div_pos ht (Nat.cast_pos.mpr hm)
  let A := C*r p^3*D p^(1/4 : ℝ)/p.t.val^(3/2 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have heq (q : ℕ) : C*r p^3*D p^(1/4 : ℝ) /
        (p.t.val^(3/2 : ℝ)*((q : ℝ)*p.t.val/mt p)^(3/2 : ℝ)) =
      A*((q : ℝ)*(p.t.val/mt p))^(-3/2 : ℝ) := by
    rw [show (-3/2 : ℝ) = -(3/2 : ℝ) by ring,
      Real.rpow_neg (by positivity : 0 ≤ (q : ℝ)*(p.t.val/mt p))]
    have hmul : (q : ℝ)*p.t.val/mt p = (q : ℝ)*(p.t.val/mt p) := by ring
    rw [hmul]
    dsimp [A]
    ring
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [heq]
  rw [← Finset.mul_sum]
  calc
    A*(∑ q ∈ S, ((q : ℝ)*(p.t.val/mt p))^(-3/2 : ℝ)) ≤
        A*(3*Real.sqrt 2/((p.t.val/mt p)*Real.sqrt (D p)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (finite_mesh_tail htail _ _ hτ (inv_pos.mpr hd)
          hs.2.2.2.2.2.2.2.1.2.1 S hS) hA
    _ ≤ (12*Real.sqrt 2*C)*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ) :=
      collision_coefficient_bound hs hC

end SFLean.Full.W.LTX032

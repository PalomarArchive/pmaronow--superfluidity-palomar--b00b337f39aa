module

public import SFLean.W.SDX037.SpectralForms

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.RESID01

theorem rayleigh_heat_compression {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : κ → H) (hb : ∀ n, ‖b n‖ = 1) (E : κ → ℝ)
    (v : ι → H) (ho : Orthonormal ℂ v) (q : ι → ℝ)
    (β : ℝ) (hβ : 0 ≤ β) (hheat : Summable (fun n => Real.exp (-β * E n)))
    (hmass : ∀ i, HasSum (fun n => ‖inner ℂ (b n) (v i)‖ ^ 2) 1)
    (henergy : ∀ i, Summable (fun n => E n * ‖inner ℂ (b n) (v i)‖ ^ 2))
    (hbound : ∀ i, (∑' n, E n * ‖inner ℂ (b n) (v i)‖ ^ 2) ≤ q i)
    (s : Finset ι) :
    (∑ i ∈ s, Real.exp (-β * q i)) ≤ ∑' n, Real.exp (-β * E n) := by
  let p : ι → κ → ℝ := fun i n => ‖inner ℂ (b n) (v i)‖ ^ 2
  have hp_le (i : ι) (n : κ) : p i n ≤ 1 := by
    rw [← (hmass i).tsum_eq]
    exact (hmass i).summable.le_tsum n (fun _ _ => sq_nonneg _)
  have hrows (i : ι) : Summable (fun n => Real.exp (-β * E n) * p i n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (fun n => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp_le i n)
          (Real.exp_nonneg (-β * E n))) hheat
  have hjensen (i : ι) :
      Real.exp (-β * q i) ≤ ∑' n, Real.exp (-β * E n) * p i n := by
    calc
      Real.exp (-β * q i) ≤ Real.exp (-β * ∑' n, E n * p i n) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (hbound i) (neg_nonpos.mpr hβ)
      _ ≤ _ := SFLean.Full.W.SDX037.weighted_exp_bound (p i) E _ β
        (fun _ => sq_nonneg _) (hmass i).summable (hmass i).tsum_eq
        (henergy i) rfl (hrows i)
  have hbessel (n : κ) : ∑ i ∈ s, p i n ≤ 1 := by
    simpa only [p, norm_inner_symm (b n), hb n, one_pow] using
      ho.sum_inner_products_le (s := s) (b n)
  calc
    ∑ i ∈ s, Real.exp (-β * q i) ≤
        ∑ i ∈ s, ∑' n, Real.exp (-β * E n) * p i n :=
      Finset.sum_le_sum (fun i _ => hjensen i)
    _ = ∑' n, ∑ i ∈ s, Real.exp (-β * E n) * p i n :=
      (Summable.tsum_finsetSum (fun i _ => hrows i)).symm
    _ ≤ ∑' n, Real.exp (-β * E n) := by
      apply Summable.tsum_le_tsum _ (summable_sum (fun i _ => hrows i)) hheat
      intro n
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbessel n)
        (Real.exp_nonneg (-β * E n))

end SFLean.Full.W.RESID01

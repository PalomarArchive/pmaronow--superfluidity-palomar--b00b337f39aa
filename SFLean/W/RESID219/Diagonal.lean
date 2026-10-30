module

public import SFLean.Full.Contrib.RESID219.Coordinates
public import SFLean.W.OPW043.MinmaxComparison
public import SFLean.W.THX001.FormBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID219
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219

theorem lower_on_coordinate_tail {U : Set Point} {j : ℕ}
    (a : ℕ → ℝ) (c : Scalar (.container U) j →ₗ[ℂ] (ProductIndex j → ℂ))
    (e : ℕ ≃ ProductIndex j) (hm : Monotone (fun k => productEnergy a (e k)))
    (u : Jet (.container U) j)
    (hnorm : HasSum (fun m => ‖c u.1 m‖ ^ 2) (‖u.1‖ ^ 2))
    (henergy : ∀ S : Finset (ProductIndex j),
      ∑ m ∈ S, productEnergy a m * ‖c u.1 m‖ ^ 2 ≤ kinetic u)
    (k : ℕ) (htail : ∀ i < k, c u.1 (e i) = 0) :
    productEnergy a (e k) * ‖u.1‖ ^ 2 ≤ kinetic u := by
  classical
  have hmass : Tendsto (fun n => ∑ i ∈ Finset.range n, ‖c u.1 (e i)‖ ^ 2)
      atTop (𝓝 (‖u.1‖ ^ 2)) :=
    ((e.hasSum_iff).2 hnorm).tendsto_sum_nat
  apply le_of_tendsto (hmass.const_mul (productEnergy a (e k)))
  apply Eventually.of_forall
  intro n
  calc
    productEnergy a (e k) * (∑ i ∈ Finset.range n, ‖c u.1 (e i)‖ ^ 2) ≤
        ∑ i ∈ Finset.range n, productEnergy a (e i) * ‖c u.1 (e i)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i < k
      · simp [htail i hi]
      · exact mul_le_mul_of_nonneg_right (hm (Nat.le_of_not_gt hi)) (sq_nonneg _)
    _ = ∑ m ∈ (Finset.range n).image e,
        productEnergy a m * ‖c u.1 m‖ ^ 2 := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ heq => e.injective heq
    _ ≤ kinetic u := henergy _

theorem minmax_lower_of_product_coordinates {U : Set Point} {j : ℕ}
    (a : ℕ → ℝ) (c : Scalar (.container U) j →ₗ[ℂ] (ProductIndex j → ℂ))
    (e : ℕ ≃ ProductIndex j) (hm : Monotone (fun k => productEnergy a (e k)))
    (hc : ∀ u ∈ formDomain (.container U) (-1) j univ false,
      HasSum (fun m => ‖c u.1 m‖ ^ 2) (‖u.1‖ ^ 2) ∧
      ∀ S : Finset (ProductIndex j),
        ∑ m ∈ S, productEnergy a m * ‖c u.1 m‖ ^ 2 ≤ kinetic u)
    (k : ℕ) :
    (productEnergy a (e k) : EReal) ≤
      minmaxOn (formDomain (.container U) (-1) j univ false) kinetic k := by
  let s : Jet (.container U) j →ₗ[ℂ] Scalar (.container U) j := LinearMap.fst ℂ _ _
  let F : Jet (.container U) j →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun i => (LinearMap.proj (e i)).comp (c.comp s)
  apply SFLean.Full.W.OPW043.minmax_ge_of_finite_coordinates s _ kinetic k _ F
    (SFLean.Full.W.THX001.form_scalar_injOn (.container U) (-1) j univ false)
  intro u hu hFu
  apply lower_on_coordinate_tail a c e hm u (hc u hu).1 (hc u hu).2 k
  intro i hi
  exact congrFun hFu ⟨i, hi⟩

end SFLean.Full.W.RESID219

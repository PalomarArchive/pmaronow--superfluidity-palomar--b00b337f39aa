module

public import SFLean.Full.Contrib.RESID219.Coordinates
public import SFLean.W.OPW033.Enumeration
public import SFLean.W.OPW035.GaussianLatticeHeat

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID219
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219

theorem finite_sublevel_of_tendsto (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (E : ℝ) :
    {k | a k ≤ E}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (eventually_gt_atTop E))
  apply (Set.finite_Iio N).subset
  intro k hk
  exact lt_of_not_ge (fun h => (hN k h).not_ge hk)

theorem productEnergy_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {j : ℕ} (m : ProductIndex j) : 0 ≤ productEnergy a m :=
  Finset.sum_nonneg (fun i _ => ha (m i))

theorem finite_product_sublevel (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hatop : Tendsto a atTop atTop) (j : ℕ) (E : ℝ) :
    {m : ProductIndex j | productEnergy a m ≤ E}.Finite := by
  apply (Set.Finite.pi (fun _ : Fin j => finite_sublevel_of_tendsto a hatop E)).subset
  intro m hm i _
  exact (Finset.single_le_sum (fun l _ => ha (m l)) (Finset.mem_univ i)).trans hm

theorem product_energy_enumeration (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hatop : Tendsto a atTop atTop) (j : ℕ) (hj : 0 < j) :
    ∃ e : ℕ ≃ ProductIndex j, Monotone (fun k => productEnergy a (e k)) := by
  let : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  apply SFLean.Full.W.OPW033.exists_monotone_equiv_of_finite_sublevels
  intro m
  exact finite_product_sublevel a ha hatop j (productEnergy a m)

theorem product_heat_le_power (a : ℕ → ℝ) (j : ℕ) (T : ℝ) (_hT : 0 < T) :
    (∑' m : ProductIndex j,
      ENNReal.ofReal (Real.exp (-productEnergy a m / T))) ≤
        (∑' k, ENNReal.ofReal (Real.exp (-a k / T))) ^ j := by
  have he (m : ProductIndex j) :
      ENNReal.ofReal (Real.exp (-productEnergy a m / T)) =
        ∏ i, ENNReal.ofReal (Real.exp (-a (m i) / T)) := by
    simpa only [productEnergy, div_eq_mul_inv, mul_neg, neg_mul, mul_comm] using
      SFLean.Full.W.OPW035.ofReal_exp_neg_mul_sum T⁻¹ (fun i => a (m i))
  simp_rw [he]
  simpa using SFLean.Full.W.OPW035.tsum_pi_prod_le
    (fun (_ : Fin j) k => ENNReal.ofReal (Real.exp (-a k / T)))

end SFLean.Full.W.RESID219

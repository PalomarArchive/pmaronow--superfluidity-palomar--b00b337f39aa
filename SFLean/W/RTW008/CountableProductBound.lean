module

public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace SFLean.Full.W.RTW008

/-- The finite exponential bound for nonnegative real weights. -/
lemma prod_one_add_ofReal_le_exp_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∏ i ∈ s, (1 + ENNReal.ofReal (w i))) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ s, w i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  apply Finset.prod_le_prod
  intro i hi
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hw i hi)]
  exact ENNReal.ofReal_le_ofReal (by simpa [add_comm] using Real.add_one_le_exp (w i))

/-- Sum over all finite subsets, with no compatibility restriction on the subsets. -/
lemma tsum_finset_prod_ofReal_le_exp_tsum {ι : Type*} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    (∑' s : Finset ι, ∏ i ∈ s, ENNReal.ofReal (w i)) ≤
      ENNReal.ofReal (Real.exp (∑' i, w i)) := by
  classical
  apply ENNReal.summable.tsum_le_of_sum_le
  intro families
  let U := families.biUnion id
  have hsub : families ⊆ U.powerset := by
    intro s hs
    rw [Finset.mem_powerset]
    exact Finset.subset_biUnion_of_mem id hs
  calc
    _ ≤ ∑ s ∈ U.powerset, ∏ i ∈ s, ENNReal.ofReal (w i) :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∏ i ∈ U, (1 + ENNReal.ofReal (w i)) := (Finset.prod_one_add U).symm
    _ ≤ ENNReal.ofReal (Real.exp (∑ i ∈ U, w i)) :=
      prod_one_add_ofReal_le_exp_sum U w (fun i _ => hw i)
    _ ≤ ENNReal.ofReal (Real.exp (∑' i, w i)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hs.sum_le_tsum U (fun i _ => hw i)))

theorem CountableProductBoundStatement_holds :
    SFLean.Full.Routes.CountableProductBoundStatement := by
  intro K Rc P Q p c hp _hc hs
  apply tsum_finset_prod_ofReal_le_exp_tsum _ _ hs
  intro F
  unfold SFLean.Full.Routes.activity
  split_ifs
  · exact pow_nonneg (mul_nonneg hp (Real.exp_pos _).le) _
  · exact le_rfl

end SFLean.Full.W.RTW008

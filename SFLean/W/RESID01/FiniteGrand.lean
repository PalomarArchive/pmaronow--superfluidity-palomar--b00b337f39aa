module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators

namespace SFLean.Full.W.RESID01

def occupationWeight {ι : Type*} (w : ι → ℝ) (n : ι →₀ ℕ) : ℝ :=
  n.prod (fun k m => w k ^ m)

theorem occupationWeight_nonneg {ι : Type*} (w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (n : ι →₀ ℕ) : 0 ≤ occupationWeight w n :=
  Finset.prod_nonneg (fun k _ => pow_nonneg (hw k) _)

theorem finite_occupation_geometric {ι : Type*} (w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k < 1) (s : Finset (ι →₀ ℕ)) :
    (∑ n ∈ s, occupationWeight w n) ≤
      Real.exp (∑ k ∈ s.biUnion Finsupp.support, -Real.log (1 - w k)) := by
  let R := s.biUnion Finsupp.support
  let f : (ι →₀ ℕ) → R → ℕ := fun n k => n k.val
  let t : R → Finset ℕ := fun k => Finset.range (s.sup (fun n => n k.val) + 1)
  have hsupp (n) (hn : n ∈ s) : n.support ⊆ R :=
    Finset.subset_biUnion_of_mem Finsupp.support hn
  have hinj : Set.InjOn f (s : Set (ι →₀ ℕ)) := by
    intro n hn m hm he
    apply Finsupp.ext
    intro k
    by_cases hk : k ∈ R
    · exact congrFun he ⟨k, hk⟩
    · rw [Finsupp.notMem_support_iff.mp (fun h => hk (hsupp n hn h)),
        Finsupp.notMem_support_iff.mp (fun h => hk (hsupp m hm h))]
  have hmem : s.image f ⊆ Fintype.piFinset t := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro k
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun n : ι →₀ ℕ => n k.val) hn))
  have heq (n) (hn : n ∈ s) : occupationWeight w n = ∏ k : R, w k.val ^ f n k := by
    rw [occupationWeight, Finsupp.prod_of_support_subset n (hsupp n hn)
      (fun k m => w k ^ m) (by simp)]
    exact (Finset.prod_attach R _).symm
  calc
    ∑ n ∈ s, occupationWeight w n = ∑ v ∈ s.image f, ∏ k : R, w k.val ^ v k := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl heq
    _ ≤ ∑ v ∈ Fintype.piFinset t, ∏ k : R, w k.val ^ v k :=
      Finset.sum_le_sum_of_subset_of_nonneg hmem
        (fun _ _ _ => Finset.prod_nonneg (fun k _ => pow_nonneg (hw k.val) _))
    _ = ∏ k : R, ∑ m ∈ t k, w k.val ^ m := (Finset.prod_univ_sum t _).symm
    _ ≤ ∏ k : R, (1 - w k.val)⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro k _
        exact Finset.sum_nonneg (fun _ _ => pow_nonneg (hw k.val) _)
      · intro k _
        have hg := summable_geometric_of_lt_one (hw k.val) (hw1 k.val)
        simpa only [tsum_geometric_of_lt_one (hw k.val) (hw1 k.val)] using
          hg.sum_le_tsum (t k) (fun _ _ => pow_nonneg (hw k.val) _)
    _ = Real.exp (∑ k ∈ R, -Real.log (1 - w k)) := by
      rw [← Finset.sum_attach R (fun k => -Real.log (1 - w k)), Real.exp_sum]
      exact Finset.prod_congr rfl (fun k _ => by
        rw [Real.exp_neg, Real.exp_log (sub_pos.mpr (hw1 k.val))])

theorem occupation_grand_bound {ι : Type*} (w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k < 1)
    (c : ℕ → ℝ) (hc : Summable c)
    (hmoment : ∀ (R : Finset ι) (m : ℕ),
      (∑ k ∈ R, w k ^ (m + 1) / (m + 1 : ℝ)) ≤ c m) :
    Summable (occupationWeight w) ∧
      (∑' n, occupationWeight w n) ≤ Real.exp (∑' m, c m) := by
  have hlog (R : Finset ι) :
      (∑ k ∈ R, -Real.log (1 - w k)) ≤ ∑' m, c m := by
    have hs (k : ι) := Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_nonneg (hw k)]; exact hw1 k)
    have hsum := hasSum_sum (fun k (_ : k ∈ R) => hs k)
    rw [← hsum.tsum_eq]
    exact Summable.tsum_le_tsum (hmoment R) hsum.summable hc
  have hfinite (s : Finset (ι →₀ ℕ)) :
      (∑ n ∈ s, occupationWeight w n) ≤ Real.exp (∑' m, c m) :=
    (finite_occupation_geometric w hw hw1 s).trans
      (Real.exp_le_exp.mpr (hlog _))
  exact ⟨summable_of_sum_le (occupationWeight_nonneg w hw) hfinite,
    Real.tsum_le_of_sum_le (occupationWeight_nonneg w hw) hfinite⟩

end SFLean.Full.W.RESID01

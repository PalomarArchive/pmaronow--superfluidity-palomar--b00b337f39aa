module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace SFLean.Full.W.AMM36

def occupationDegree (f : ℕ →₀ ℕ) : ℕ :=
  f.sum fun m r => (m + 1) * r

def occupationFactor (x : ℕ → ℝ) (m r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (x m) ^ r / (r.factorial : ℝ≥0∞)

def occupationMass (x : ℕ → ℝ) (f : ℕ →₀ ℕ) : ℝ≥0∞ :=
  f.prod (occupationFactor x)

@[simp] theorem occupationFactor_zero (x : ℕ → ℝ) (m : ℕ) :
    occupationFactor x m 0 = 1 := by
  simp [occupationFactor]

def extendOccupation (L : ℕ) (o : Fin L → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range L)
    (fun m => if h : m < L then o ⟨m, h⟩ else 0) (by
      intro m hm
      by_contra h
      simp only [Finset.mem_range, not_lt] at h
      simp [Nat.not_lt.mpr h] at hm)

@[simp] theorem extendOccupation_lt (L : ℕ) (o : Fin L → ℕ) (m : Fin L) :
    extendOccupation L o m = o m := by
  simp [extendOccupation, m.isLt]

theorem extendOccupation_ge (L : ℕ) (o : Fin L → ℕ) (m : ℕ) (h : L ≤ m) :
    extendOccupation L o m = 0 := by
  simp [extendOccupation, Nat.not_lt.mpr h]

theorem extendOccupation_support (L : ℕ) (o : Fin L → ℕ) :
    (extendOccupation L o).support ⊆ Finset.range L :=
  Finsupp.support_onFinset_subset

theorem extendOccupation_injective (L : ℕ) : Function.Injective (extendOccupation L) := by
  intro o p h
  funext m
  simpa using congrArg (fun f : ℕ →₀ ℕ => f (m : ℕ)) h

theorem occupationDegree_extend (L : ℕ) (o : Fin L → ℕ) :
    occupationDegree (extendOccupation L o) = ∑ m : Fin L, (m.val + 1) * o m := by
  rw [occupationDegree, Finsupp.sum_of_support_subset _ (extendOccupation_support L o)
    (fun m r => (m + 1) * r) (by simp)]
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem occupationMass_extend (x : ℕ → ℝ) (L : ℕ) (o : Fin L → ℕ) :
    occupationMass x (extendOccupation L o) = ∏ m : Fin L, occupationFactor x m (o m) := by
  rw [occupationMass, Finsupp.prod_of_support_subset _ (extendOccupation_support L o)
    (occupationFactor x) (by simp)]
  rw [← Fin.prod_univ_eq_prod_range]
  simp

theorem extendOccupation_restrict (f : ℕ →₀ ℕ) (L : ℕ)
    (h : f.support ⊆ Finset.range L) :
    extendOccupation L (fun m => f m) = f := by
  ext m
  by_cases hm : m < L
  · exact extendOccupation_lt L (fun m => f m) ⟨m, hm⟩
  · rw [extendOccupation_ge L _ m (Nat.le_of_not_lt hm)]
    symm
    exact Finsupp.notMem_support_iff.mp (fun hf => hm (Finset.mem_range.mp (h hf)))

theorem occupationDegree_term_le (f : ℕ →₀ ℕ) (m : ℕ) :
    (m + 1) * f m ≤ occupationDegree f := by
  by_cases hm : m ∈ f.support
  · change (m + 1) * f m ≤ ∑ i ∈ f.support, (i + 1) * f i
    exact Finset.single_le_sum (f := fun i => (i + 1) * f i)
      (fun _ _ => Nat.zero_le _) hm
  · simp [Finsupp.notMem_support_iff.mp hm]

theorem occupation_le_degree (f : ℕ →₀ ℕ) (m : ℕ) :
    f m ≤ occupationDegree f :=
  (Nat.le_mul_of_pos_left (f m) (Nat.succ_pos m)).trans (occupationDegree_term_le f m)

theorem occupation_support_degree (f : ℕ →₀ ℕ) :
    f.support ⊆ Finset.range (occupationDegree f) := by
  intro m hm
  have hp : 0 < f m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
  have ht := occupationDegree_term_le f m
  have : m + 1 ≤ (m + 1) * f m := Nat.le_mul_of_pos_right (m + 1) hp
  exact Finset.mem_range.mpr (by omega)

def boundedOccupationEquiv (J : ℕ) :
    {o : Fin J → Fin (J + 1) // (∑ m, (m.val + 1) * (o m).val) = J} ≃
      {f : ℕ →₀ ℕ // occupationDegree f = J} where
  toFun o := ⟨extendOccupation J (fun m => (o.val m).val), by
    rw [occupationDegree_extend]
    exact o.property⟩
  invFun f := ⟨fun m => ⟨f.val m, by
      have := occupation_le_degree f.val m
      rw [f.property] at this
      omega⟩, by
    change (∑ m : Fin J, (m.val + 1) * f.val m) = J
    rw [← occupationDegree_extend, extendOccupation_restrict f.val J]
    · exact f.property
    · simpa [f.property] using occupation_support_degree f.val⟩
  left_inv o := by
    apply Subtype.ext
    funext m
    apply Fin.ext
    exact extendOccupation_lt J (fun m => (o.val m).val) m
  right_inv f := by
    apply Subtype.ext
    apply extendOccupation_restrict
    simpa [f.property] using occupation_support_degree f.val

theorem coefficient_eq_fiber (x : ℕ → ℝ) (J : ℕ) :
    (∑ o : Fin J → Fin (J + 1),
      if (∑ m, (m.val + 1) * (o m).val) = J then
        ∏ m : Fin J, occupationFactor x m (o m).val else 0) =
      ∑' f : {f : ℕ →₀ ℕ // occupationDegree f = J}, occupationMass x f.val := by
  rw [← (boundedOccupationEquiv J).tsum_eq]
  change _ = ∑' o : {o : Fin J → Fin (J + 1) //
      (∑ m, (m.val + 1) * (o m).val) = J},
    occupationMass x (extendOccupation J (fun m => (o.val m).val))
  simp_rw [occupationMass_extend]
  classical
  rw [← tsum_fintype (L := SummationFilter.unconditional _)
    (fun o : Fin J → Fin (J + 1) =>
      if (∑ m, (m.val + 1) * (o m).val) = J then
        ∏ m : Fin J, occupationFactor x m (o m).val else 0)]
  symm
  convert (tsum_subtype {o : Fin J → Fin (J + 1) |
    (∑ m, (m.val + 1) * (o m).val) = J}
    (fun o => ∏ m : Fin J, occupationFactor x m (o m).val)) using 1
  · apply tsum_congr
    intro o
    apply Finset.prod_congr rfl
    intro m hm
    rfl
  · apply tsum_congr
    intro o
    by_cases ho : (∑ m : Fin J, (m.val + 1) * (o m).val) = J <;>
      simp [Set.indicator, ho]

theorem tsum_coefficients_eq_mass (x : ℕ → ℝ) :
    (∑' J : ℕ, ∑ o : Fin J → Fin (J + 1),
      if (∑ m, (m.val + 1) * (o m).val) = J then
        ∏ m : Fin J, occupationFactor x m (o m).val else 0) =
      ∑' f : ℕ →₀ ℕ, occupationMass x f := by
  simp_rw [coefficient_eq_fiber]
  exact ENNReal.tsum_fiberwise (occupationMass x) occupationDegree

end SFLean.Full.W.AMM36

module

public import SFLean.Full.Routes.NominalNodes
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.RTW052

def kernel (a : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / a)

def integerKernel (a : ℝ) (z : ℤ) : ℝ := kernel a z.natAbs

def kernelMass (a : ℝ) : ℝ := ∑' z : ℤ, integerKernel a z

lemma kernel_nonneg (a : ℝ) (n : ℕ) : 0 ≤ kernel a n := (Real.exp_pos _).le

lemma kernel_antitone {a : ℝ} (ha : 0 < a) : Antitone (kernel a) := by
  intro m n h
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr h)) ha.le

lemma integerKernel_summable {a : ℝ} (ha : 0 < a) : Summable (integerKernel a) := by
  have h : Summable (fun n : ℕ => kernel a n) := by
    simpa [kernel, div_eq_mul_inv, neg_mul] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (inv_pos.mpr ha)))
  rw [summable_int_iff_summable_nat_and_neg]
  simpa [integerKernel] using And.intro h h

lemma kernelMass_nonneg (a : ℝ) : 0 ≤ kernelMass a :=
  tsum_nonneg (fun _ => kernel_nonneg _ _)

lemma one_le_kernelMass {a : ℝ} (ha : 0 < a) : 1 ≤ kernelMass a := by
  simpa [kernelMass, integerKernel, kernel] using
    (integerKernel_summable ha).le_tsum 0 (fun _ _ => kernel_nonneg _ _)

lemma sum_integerKernel_le {a : ℝ} (ha : 0 < a) {ι : Type*}
    (S : Finset ι) (f : ι → ℤ) (hf : Set.InjOn f S) :
    (∑ i ∈ S, integerKernel a (f i)) ≤ kernelMass a := by
  rw [← Finset.sum_image hf]
  exact (integerKernel_summable ha).sum_le_tsum _ (fun _ _ => kernel_nonneg _ _)

lemma sum_kernel_le {a : ℝ} (ha : 0 < a) {ι : Type*}
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    (∑ i ∈ S, kernel a (f i)) ≤ kernelMass a := by
  simpa [integerKernel] using sum_integerKernel_le ha S (fun i => (f i : ℤ))
    (fun i hi j hj h => hf hi hj (Int.natCast_inj.mp h))

lemma kernel_min_le (a : ℝ) (m n : ℕ) :
    kernel a (min m n) ≤ kernel a m + kernel a n := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (kernel_nonneg _ _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (kernel_nonneg _ _)

def gap : (K : ℕ) → ZMod K → ZMod K → ℕ
  | 0, x, y => (x - y).natAbs
  | k+1, x, y => min (Nat.dist x.val y.val) (k+1 - Nat.dist x.val y.val)

def lineKernel (a : ℝ) {K : ℕ} (x y : ZMod K) : ℝ := kernel a (gap K x y)

lemma lineKernel_nonneg (a : ℝ) {K : ℕ} (x y : ZMod K) :
    0 ≤ lineKernel a x y := kernel_nonneg _ _

lemma circular_sum_le {a : ℝ} (ha : 0 < a) (K c : ℕ) (hc : c < K)
    (S : Finset ℕ) (hS : ∀ m ∈ S, m < K) :
    (∑ m ∈ S, kernel a (min (Nat.dist m c) (K - Nat.dist m c))) ≤
      4 * kernelMass a := by
  let A := S.filter (fun m => m ≤ c)
  let B := S.filter (fun m => ¬m ≤ c)
  have hpartition (f : ℕ → ℝ) : (∑ m ∈ S, f m) =
      (∑ m ∈ A, f m) + ∑ m ∈ B, f m := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun m => m ≤ c) f).symm
  have hdA : Set.InjOn (fun m => Nat.dist m c) A := by
    intro m hm n hn h
    obtain ⟨hm, hm'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    change Nat.dist m c = Nat.dist n c at h
    simp only [Nat.dist] at h
    omega
  have hdB : Set.InjOn (fun m => Nat.dist m c) B := by
    intro m hm n hn h
    obtain ⟨hm, hm'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    change Nat.dist m c = Nat.dist n c at h
    simp only [Nat.dist] at h
    omega
  have heA : Set.InjOn (fun m => K - Nat.dist m c) A := by
    intro m hm n hn h
    obtain ⟨hm, hm'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    have hmK := hS m hm
    have hnK := hS n hn
    change K - Nat.dist m c = K - Nat.dist n c at h
    simp only [Nat.dist] at h
    omega
  have heB : Set.InjOn (fun m => K - Nat.dist m c) B := by
    intro m hm n hn h
    obtain ⟨hm, hm'⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    have hmK := hS m hm
    have hnK := hS n hn
    change K - Nat.dist m c = K - Nat.dist n c at h
    simp only [Nat.dist] at h
    omega
  have hA := sum_kernel_le ha A _ hdA
  have hB := sum_kernel_le ha B _ hdB
  have hA' := sum_kernel_le ha A _ heA
  have hB' := sum_kernel_le ha B _ heB
  calc
    _ ≤ ∑ m ∈ S, (kernel a (Nat.dist m c) + kernel a (K - Nat.dist m c)) :=
      Finset.sum_le_sum (fun m _ => kernel_min_le a _ _)
    _ = (∑ m ∈ A, kernel a (Nat.dist m c)) +
        (∑ m ∈ B, kernel a (Nat.dist m c)) +
        ((∑ m ∈ A, kernel a (K - Nat.dist m c)) +
        ∑ m ∈ B, kernel a (K - Nat.dist m c)) := by
      rw [Finset.sum_add_distrib, hpartition, hpartition]
    _ ≤ _ := by linarith

lemma sum_lineKernel_le {a : ℝ} (ha : 0 < a) {K : ℕ}
    (S : Finset (ZMod K)) (y : ZMod K) :
    (∑ x ∈ S, lineKernel a x y) ≤ 4 * kernelMass a := by
  cases K with
  | zero =>
    exact (sum_integerKernel_le ha S (fun x => x-y)
      (fun _ _ _ _ h => sub_left_injective h)).trans (by
        have := kernelMass_nonneg a
        linarith)
  | succ k =>
    have hv : Set.InjOn (fun x : ZMod (k+1) => x.val) S :=
      fun _ _ _ _ h => ZMod.val_injective _ h
    have heq : (∑ x ∈ S, lineKernel a x y) =
        ∑ m ∈ S.image (fun x => x.val),
          kernel a (min (Nat.dist m y.val) (k+1 - Nat.dist m y.val)) := by
      rw [Finset.sum_image hv]
      rfl
    rw [heq]
    apply circular_sum_le ha _ _ (ZMod.val_lt y)
    intro m hm
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
    exact ZMod.val_lt z

def lineMass (a : ℝ) : ℝ := 4 * kernelMass a

lemma lineMass_nonneg (a : ℝ) : 0 ≤ lineMass a :=
  mul_nonneg (by norm_num) (kernelMass_nonneg a)

lemma one_le_lineMass {a : ℝ} (ha : 0 < a) : 1 ≤ lineMass a := by
  have := one_le_kernelMass ha
  dsimp [lineMass]
  linarith

lemma gap_comm {K : ℕ} (x y : ZMod K) : gap K x y = gap K y x := by
  cases K with
  | zero =>
    change (x-y).natAbs = (y-x).natAbs
    rw [← Int.natAbs_neg (x-y)]
    congr 1
    omega
  | succ k => simp only [gap, Nat.dist_comm]

lemma lineKernel_comm (a : ℝ) {K : ℕ} (x y : ZMod K) :
    lineKernel a x y = lineKernel a y x := congrArg (kernel a) (gap_comm x y)

lemma lineKernel_le_one {a : ℝ} (ha : 0 < a) {K : ℕ} (x y : ZMod K) :
    lineKernel a x y ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ha.le

lemma sum_lineKernel_comp_le {a : ℝ} (ha : 0 < a) {K : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → ZMod K) (hf : Set.InjOn f S) (t : ZMod K) :
    (∑ i ∈ S, lineKernel a t (f i)) ≤ lineMass a := by
  simp_rw [lineKernel_comm a t]
  calc
    _ = ∑ z ∈ S.image f, lineKernel a z t := (Finset.sum_image hf).symm
    _ ≤ _ := sum_lineKernel_le ha _ _

end SFLean.Full.W.RTW052

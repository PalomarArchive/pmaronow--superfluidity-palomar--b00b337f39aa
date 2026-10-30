module

public import SFLean.W.RTW010.AnimalCount
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! Finite family activity bounds and the resulting summable series. -/

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW010

open SFLean.Full.Routes

theorem activity_nonneg {K Rc : ℕ} (P Q : List (Cell K)) {p c : ℝ}
    (hp : 0 ≤ p) (F : Finset (Cell K)) : 0 ≤ activity Rc P Q p c F := by
  unfold activity
  split_ifs <;> positivity

theorem sum_toFinset_le_list {α : Type*} [DecidableEq α] (L : List α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ L.toFinset, f x) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      exact ih.trans (le_add_of_nonneg_left (hf x))
    · rw [Finset.sum_insert hx]
      exact add_le_add_right ih _

theorem finite_animal_cover_card
    (hcount : AnimalCountStatement) (hassign : AnimalAssignmentStatement)
    (hball : BallCountStatement) {K r n : ℕ} (P Q : List (Cell K))
    (hK : validPeriod K) (hr : 1 ≤ r) (hQ : Q ≠ []) (hn : 1 ≤ n)
    (s : Finset (Finset (Cell K)))
    (hs : ∀ F ∈ s, admissible r P Q F ∧ F.card = n) :
    s.card ≤ ((P.toFinset.filter fun z => pointDistance z Q ≤ r*(n+1)).card *
      (2*r+1)^3) * (2*r+1)^(6*(n-1)) := by
  let Z := P.toFinset.filter fun z => pointDistance z Q ≤ r*(n+1)
  let U := s.biUnion id
  let A := fun z => U.filter fun x => dist z x ≤ r
  let T := fun x => s.filter fun F => x ∈ F
  have hcover : s ⊆ Z.biUnion (fun z => (A z).biUnion T) := by
    intro F hF
    obtain ⟨z, hz, x, hx, hzx, hd⟩ := hassign K r P Q F hK hr hQ (hs F hF).1
    refine Finset.mem_biUnion.mpr ⟨z, ?_, Finset.mem_biUnion.mpr ⟨x, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz, by simpa [(hs F hF).2] using hd⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, hF, hx⟩, hzx⟩
    · exact Finset.mem_filter.mpr ⟨hF, hx⟩
  have hT (x : Cell K) : (T x).card ≤ (2*r+1)^(6*(n-1)) := by
    have hsub : (T x : Set (Finset (Cell K))) ⊆ animalFamily r n x := by
      intro F hF
      obtain ⟨hFs, hx⟩ := Finset.mem_filter.mp hF
      exact ⟨(hs F hFs).2, hx, (hs F hFs).1.1⟩
    have hb := hcount K r n x hK hr hn
    have hc := (Set.ncard_le_ncard hsub hb.1).trans hb.2
    simpa using hc
  calc
    s.card ≤ (Z.biUnion fun z => (A z).biUnion T).card := Finset.card_le_card hcover
    _ ≤ ∑ z ∈ Z, ((A z).biUnion T).card := Finset.card_biUnion_le
    _ ≤ ∑ z ∈ Z, ((2*r+1)^3 * (2*r+1)^(6*(n-1))) := by
      apply Finset.sum_le_sum
      intro z hz
      calc
        ((A z).biUnion T).card ≤ ∑ x ∈ A z, (T x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ A z, (2*r+1)^(6*(n-1)) := Finset.sum_le_sum fun x _ => hT x
        _ = (A z).card * (2*r+1)^(6*(n-1)) := by simp
        _ ≤ (2*r+1)^3 * (2*r+1)^(6*(n-1)) :=
          Nat.mul_le_mul_right _ (hball K hK r z (A z) (fun x hx => (Finset.mem_filter.mp hx).2))
    _ = _ := by simp [Z, Nat.mul_assoc]

theorem animal_weight_le_q {r m : ℕ} {p c : ℝ} (hp : 0 ≤ p) :
    (2*(r:ℝ)+1)^(6*m) * (p*Real.exp c)^(m+1) ≤ (qvalue r p c)^(m+1) := by
  have hb : 1 ≤ 2*(r:ℝ)+1 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hpow : (2*(r:ℝ)+1)^(6*m) ≤ (2*(r:ℝ)+1)^(6*(m+1)) :=
    pow_le_pow_right₀ hb (by omega)
  calc
    _ ≤ (2*(r:ℝ)+1)^(6*(m+1)) * (p*Real.exp c)^(m+1) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (qvalue r p c)^(m+1) := by
      simp only [qvalue, mul_pow, ← pow_mul]
      ring

theorem finite_activity_slice
    (hcount : AnimalCountStatement) (hassign : AnimalAssignmentStatement)
    (hball : BallCountStatement) {K r : ℕ} (P Q : List (Cell K)) {p c : ℝ}
    (hK : validPeriod K) (hr : 1 ≤ r) (hQ : Q ≠ []) (hp : 0 ≤ p)
    (m : ℕ) (s : Finset (Finset (Cell K)))
    (hs : ∀ F ∈ s, admissible r P Q F ∧ F.card = m+1) :
    (∑ F ∈ s, activity r P Q p c F) ≤
      (2*(r:ℝ)+1)^3 * (P.map fun z =>
        if pointDistance z Q ≤ r*(m+2) then (qvalue r p c)^(m+1) else 0).sum := by
  let Z := P.toFinset.filter fun z => pointDistance z Q ≤ r*(m+2)
  let L := (P.map fun z => if pointDistance z Q ≤ r*(m+2) then (1:ℝ) else 0).sum
  have hc : (s.card : ℝ) ≤ (Z.card : ℝ) * (2*(r:ℝ)+1)^3 * (2*(r:ℝ)+1)^(6*m) := by
    exact_mod_cast finite_animal_cover_card hcount hassign hball P Q hK hr hQ
      (by omega : 1 ≤ m+1) s hs
  have hZ : (Z.card : ℝ) ≤ L := by
    convert sum_toFinset_le_list P
      (fun z => if pointDistance z Q ≤ r*(m+2) then (1:ℝ) else 0)
      (fun z => by split_ifs <;> norm_num) using 1
    simp [Z, Finset.sum_boole]
  have hL : 0 ≤ L := List.sum_nonneg (by intro x hx; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num)
  have hsum : (∑ F ∈ s, activity r P Q p c F) = (s.card:ℝ)*(p*Real.exp c)^(m+1) := by
    calc
      _ = ∑ _F ∈ s, (p*Real.exp c)^(m+1) := by
        apply Finset.sum_congr rfl
        intro F hF
        rw [activity, ite_eq_left (hs F hF).1, (hs F hF).2]
      _ = _ := by simp
  have hmul : L*(2*(r:ℝ)+1)^3*(qvalue r p c)^(m+1) =
      (2*(r:ℝ)+1)^3 * (P.map fun z =>
        if pointDistance z Q ≤ r*(m+2) then (qvalue r p c)^(m+1) else 0).sum := by
    have heq : L*(qvalue r p c)^(m+1) = (P.map fun z =>
        if pointDistance z Q ≤ r*(m+2) then (qvalue r p c)^(m+1) else 0).sum := by
      unfold L
      rw [← List.sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro z hz
      split_ifs <;> simp
    rw [mul_assoc, mul_comm ((2*(r:ℝ)+1)^3), ← mul_assoc, heq, mul_comm]
  rw [hsum]
  calc
    _ ≤ ((Z.card:ℝ)*(2*(r:ℝ)+1)^3*(2*(r:ℝ)+1)^(6*m))*(p*Real.exp c)^(m+1) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (L*(2*(r:ℝ)+1)^3*(2*(r:ℝ)+1)^(6*m))*(p*Real.exp c)^(m+1) := by
      gcongr
    _ = (L*(2*(r:ℝ)+1)^3)*((2*(r:ℝ)+1)^(6*m)*(p*Real.exp c)^(m+1)) := by ring
    _ ≤ L*(2*(r:ℝ)+1)^3*(qvalue r p c)^(m+1) :=
      mul_le_mul_of_nonneg_left (animal_weight_le_q hp) (by positivity)
    _ = _ := hmul

theorem distance_tail_summable (r d : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => if d ≤ r*(m+2) then q^(m+1) else (0:ℝ)) := by
  have hg : Summable (fun m : ℕ => q^(m+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hq0 hq1).mul_right q
  exact Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
    (fun m => by split_ifs <;> simp [pow_nonneg hq0]) hg

theorem list_sum_mono {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simpa only [List.map_cons, List.sum_cons] using add_le_add (h x) ih

theorem list_finset_sum_swap {α β : Type*} (L : List α) (I : Finset β) (f : α → β → ℝ) :
    (∑ i ∈ I, (L.map fun x => f x i).sum) = (L.map fun x => ∑ i ∈ I, f x i).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem finite_activity_bound
    (hcount : AnimalCountStatement) (hassign : AnimalAssignmentStatement)
    (hball : BallCountStatement) {K r : ℕ} (P Q : List (Cell K)) {p c : ℝ}
    (hK : validPeriod K) (hr : 1 ≤ r) (hQ : Q ≠ []) (hp : 0 ≤ p)
    (hq : qvalue r p c < 1) (s : Finset (Finset (Cell K))) :
    (∑ F ∈ s, activity r P Q p c F) ≤
      (2*(r:ℝ)+1)^3 * (P.map fun z =>
        ∑' m : ℕ, if pointDistance z Q ≤ r*(m+2) then (qvalue r p c)^(m+1) else 0).sum := by
  let t := s.filter fun F => admissible r P Q F
  let I := t.image fun F => F.card-1
  have hqt : 0 ≤ qvalue r p c := by unfold qvalue; positivity
  have ht : (∑ F ∈ s, activity r P Q p c F) = ∑ F ∈ t, activity r P Q p c F := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro F hFs hFt
    have hbad : ¬admissible r P Q F := by
      intro h
      exact hFt (Finset.mem_filter.mpr ⟨hFs, h⟩)
    simp [activity, hbad]
  have hfiber : (∑ F ∈ t, activity r P Q p c F) =
      ∑ m ∈ I, ∑ F ∈ t with F.card-1 = m, activity r P Q p c F := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro F hF
    exact Finset.mem_image_of_mem _ hF
  rw [ht, hfiber]
  calc
    _ ≤ ∑ m ∈ I, (2*(r:ℝ)+1)^3 * (P.map fun z =>
        if pointDistance z Q ≤ r*(m+2) then (qvalue r p c)^(m+1) else 0).sum := by
      apply Finset.sum_le_sum
      intro m hm
      apply finite_activity_slice hcount hassign hball P Q hK hr hQ hp m
      intro F hF
      obtain ⟨hFt, hmF⟩ := Finset.mem_filter.mp hF
      have hFa := (Finset.mem_filter.mp hFt).2
      refine ⟨hFa, ?_⟩
      have hpos : 0 < F.card := Finset.card_pos.mpr hFa.1.1
      omega
    _ = (2*(r:ℝ)+1)^3 * (P.map fun z => ∑ m ∈ I,
        if pointDistance z Q ≤ r*(m+2) then (qvalue r p c)^(m+1) else 0).sum := by
      rw [← Finset.mul_sum, list_finset_sum_swap]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply list_sum_mono
      intro z
      exact (distance_tail_summable r (pointDistance z Q) hqt hq).sum_le_tsum I
        (fun m hm => by split_ifs <;> positivity)

theorem animalActivityCount_from_counts
    (hcount : AnimalCountStatement) (hassign : AnimalAssignmentStatement)
    (hball : BallCountStatement) : AnimalActivityCountStatement := by
  intro K r P Q p c hK hr hP hQ hp hc hq
  have hq1 : qvalue r p c < 1 := hq.trans_lt (by simp)
  have hb := finite_activity_bound hcount hassign hball P Q hK hr hQ hp hq1
  exact ⟨summable_of_sum_le (activity_nonneg P Q hp) hb,
    Real.tsum_le_of_sum_le (activity_nonneg P Q hp) hb⟩

theorem AnimalActivityCountStatement_holds : SFLean.Full.Routes.AnimalActivityCountStatement :=
  animalActivityCount_from_counts animalCount animalAssignment ballCount

end SFLean.Full.W.RTW010

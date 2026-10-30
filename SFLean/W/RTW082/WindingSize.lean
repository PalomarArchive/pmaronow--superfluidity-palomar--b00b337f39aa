module

public import SFLean.W.RTW082.AnimalProbability
public import SFLean.W.RTW082.WindingLength
public import SFLean.Full.Routes.RouterNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem atLeast_of_size_failure {K : ℕ} (C : Set (Cell K)) (m : ℕ)
    (h : ¬ (C.Finite ∧ C.ncard < m)) : atLeast m C := by
  by_cases hf : C.Finite
  · refine ⟨hf.toFinset, by simp, ?_⟩
    have hn : m ≤ C.ncard := le_of_not_gt (fun hlt => h ⟨hf, hlt⟩)
    simpa only [Set.ncard_eq_toFinset_card _ hf] using hn
  · obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hf m
    exact ⟨F, hF, hc.ge⟩

theorem size_failure_subset (K : ℕ) (P : List (Cell K)) :
    {B : Cell K → Bool | ¬ windingSizeOK K {y | B y = true} P} ⊆
      ⋃ x ∈ P.toFinset, {B | B x = true ∧ atLeast (K/20) (component 1 {y | B y = true} x)} := by
  intro B hB
  change ¬ ∀ C ∈ metComponents {y | B y = true} P, C.Finite ∧ C.ncard < K/20 at hB
  push Not at hB
  obtain ⟨C, hC, hfail⟩ := hB
  have hm : atLeast (K/20) C := atLeast_of_size_failure C _ (by rintro ⟨hf, hlt⟩; exact (not_lt_of_ge (hfail hf)) hlt)
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter] at hC
  obtain ⟨x, ⟨hxP, hxB⟩, rfl⟩ := hC
  have hxB' : B x = true := by simpa using hxB
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨by simpa using hxP, hxB', hm⟩⟩

theorem winding_size_tail (K : ℕ) (hK : 20 ≤ K) (P : List (Cell K))
    (ν : Measure (Cell K → Bool)) (p : ℝ) (hp : 0 ≤ p) (hrare : fieldRare ν p) :
    ν {B | ¬ windingSizeOK K {y | B y = true} P} ≤
      ENNReal.ofReal ((P.length:ℝ)*(729*p)^(K/20)) := by
  calc
    _ ≤ ν (⋃ x ∈ P.toFinset, {B | B x = true ∧
      atLeast (K/20) (component 1 {y | B y = true} x)}) := measure_mono (size_failure_subset K P)
    _ ≤ ∑ x ∈ P.toFinset, ν {B | B x = true ∧
      atLeast (K/20) (component 1 {y | B y = true} x)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ P.toFinset, ENNReal.ofReal ((729*p)^(K/20)) :=
      Finset.sum_le_sum fun x _ => rooted_tail_one K (K/20) x ν p (by omega) hp hrare
    _ = ENNReal.ofReal ((P.toFinset.card:ℝ)*(729*p)^(K/20)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le (l := P))
        (pow_nonneg (by positivity) _))

theorem winding_size_printed_tail (K : ℕ) (hK : 20 ≤ K) (ω : WindingSeed K)
    (ν : Measure (Cell K → Bool)) (p : ℝ) (hp : 0 ≤ p) (hrare : fieldRare ν p) :
    ν {B | ¬ windingSizeOK K {y | B y = true} (winding K ω)} ≤
      ENNReal.ofReal (3*(K:ℝ)*(729*p)^(K/20)) := by
  apply (winding_size_tail K hK (winding K ω) ν p hp hrare).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by positivity) _)
  exact_mod_cast winding_length_upper K ω

theorem winding_reject_split (K : ℕ) (hK : 20 ≤ K) (ω : WindingSeed K)
    (ν : Measure (Cell K → Bool)) (p : ℝ) (hp : 0 ≤ p) (hrare : fieldRare ν p) :
    ν {B | ¬ windingPass K {y | B y = true} ω} ≤
      ENNReal.ofReal (3*(K:ℝ)*(729*p)^(K/20)) +
        ν {B | windingSizeOK K {y | B y = true} (winding K ω) ∧
          ¬ windingFillOK K {y | B y = true} (winding K ω) (windingBase K ω 0)} := by
  have heq : {B : Cell K → Bool | ¬ windingPass K {y | B y = true} ω} =
      {B | ¬ windingSizeOK K {y | B y = true} (winding K ω)} ∪
        {B | windingSizeOK K {y | B y = true} (winding K ω) ∧
          ¬ windingFillOK K {y | B y = true} (winding K ω) (windingBase K ω 0)} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_union, windingPass]
    by_cases hs : windingSizeOK K {y | B y = true} (winding K ω)
    · simp only [hs, true_and, not_true_eq_false, false_or]
    · simp only [hs, false_and, not_false_eq_true, true_or]
  rw [heq]
  exact (measure_union_le _ _).trans
    (add_le_add (winding_size_printed_tail K hK ω ν p hp hrare) le_rfl)

end SFLean.Full.W.RTW082

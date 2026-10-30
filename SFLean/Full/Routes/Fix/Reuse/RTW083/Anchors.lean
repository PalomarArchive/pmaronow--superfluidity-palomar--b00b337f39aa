module

-- Reused proof work from RTW083.
public import SFLean.Full.Routes.Fix.Reuse.RTW083.AnchorGeometry
public import SFLean.Full.Routes.Fix.Reuse.RTW083.Budget

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW083

open SFLean.Full.Routes

def fillFailure (a : Vertex) (B : Vertex → Bool) : Prop :=
  ∃ x, B x = true ∧ a ∈ fill (component 1 {z | B z = true} x)

theorem fill_base_nonneg (m : ℕ) : 0 ≤ 2*(m+1:ℝ)-1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem summable_fill_series (p : ℝ) (hp : 0 ≤ p) (hsmall : p ≤ 1/1458) :
    Summable (fun m : ℕ => (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) := by
  apply Summable.of_nonneg_of_le (fun m =>
    mul_nonneg (pow_nonneg (fill_base_nonneg m) 3) (by positivity)) _
    ((summable_moment_series p hp hsmall 3).mul_left 8)
  intro m
  calc
    _ ≤ (2*(m+1:ℝ))^3 * (729*p)^(m+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (fill_base_nonneg m) (by linarith) 3
    _ = _ := by ring

theorem fillFailure_witness (hshell : ShellBoundsStatement) (hspan : ComponentSpanStatement)
    (a : Vertex) (B : Vertex → Bool)
    (hf : ∀ x, (component 1 {z | B z = true} x).Finite) (hfail : fillFailure a B) :
    ∃ m : ℕ, ∃ y ∈ integerBall a m,
      B y = true ∧ atLeast (m+1) (component 1 {z | B z = true} y) := by
  obtain ⟨x, hx, ha⟩ := hfail
  let C := (hf x).toFinset
  have he : (C : Set Vertex) = component 1 {z | B z = true} x := (hf x).coe_toFinset
  have hxc : x ∈ C := by rw [← Finset.mem_coe, he]; exact component_root 1 _ x hx
  have hc : connected 1 (C : Set Vertex) := by rw [he]; exact component_connected 1 _ x hx
  have hca : a ∈ fill C := by rwa [he]
  have hd := fill_dist_le_card hshell hspan C hc a hca x hxc
  have hpos := Finset.card_pos.mpr ⟨x, hxc⟩
  refine ⟨C.card-1, x, (mem_integerBall a x _).mpr hd, hx, C, he.le, ?_⟩
  omega

theorem fillFailure_tail (htail : AnimalTailStatement) (hshell : ShellBoundsStatement)
    (hspan : ComponentSpanStatement) (hball : BallCountStatement)
    (a : Vertex) (ν : Measure (Vertex → Bool)) (p : ℝ) (hν : IsProbabilityMeasure ν)
    (hp : 0 ≤ p) (hsmall : p ≤ 1/1458) (hrare : fieldRare ν p) :
    ν {B | fillFailure a B} ≤
      ENNReal.ofReal (∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) := by
  have hq : ((2*1+1:ℕ)^6 : ℝ) * p < 1 := by norm_num; linarith
  have hf : ∀ᵐ B ∂ν, ∀ x, (component 1 {z | B z = true} x).Finite :=
    ae_all_iff.mpr fun x => ae_component_finite ν x
      (infiniteComponentNull_of_animalTail htail 0 1 x ν p
        (Or.inl rfl) (by norm_num) hν hp hq hrare)
  let E := fun m (y : Vertex) =>
    {B : Vertex → Bool | B y = true ∧ atLeast (m+1) (component 1 {z | B z = true} y)}
  have hsub : ν {B | fillFailure a B} ≤ ν (⋃ m : ℕ, ⋃ y ∈ integerBall a m, E m y) := by
    apply measure_mono_ae
    filter_upwards [hf] with B hB
    intro hfail
    obtain ⟨m, y, hy, hE⟩ := fillFailure_witness hshell hspan a B hB hfail
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
      ⟨y, Set.mem_iUnion.mpr ⟨hy, hE⟩⟩⟩
  calc
    _ ≤ _ := hsub
    _ ≤ ∑' m : ℕ, ν (⋃ y ∈ integerBall a m, E m y) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ∑ y ∈ integerBall a m, ν (E m y) :=
      ENNReal.tsum_le_tsum fun m => measure_biUnion_finset_le _ _
    _ ≤ ∑' m : ℕ, ∑ _y ∈ integerBall a m, ENNReal.ofReal ((729*p)^(m+1)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply Finset.sum_le_sum
      intro y _
      simpa only [show ((2*1+1:ℕ)^6 : ℝ) = 729 by norm_num] using
        htail 0 1 (m+1) y ν p (Or.inl rfl) (by norm_num) (by omega) hν hp hrare
    _ ≤ ∑' m : ℕ, ((2*m+1)^3 : ℕ) * ENNReal.ofReal ((729*p)^(m+1)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul' _ le_rfl
      exact_mod_cast integerBall_card hball a m
    _ = ENNReal.ofReal (∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m =>
        mul_nonneg (pow_nonneg (fill_base_nonneg m) 3) (by positivity))
        (summable_fill_series p hp hsmall)]
      apply tsum_congr
      intro m
      rw [ENNReal.ofReal_mul (pow_nonneg (fill_base_nonneg m) 3)]
      congr 1
      have he : (2*(m+1:ℝ)-1)^3 = (((2*m+1)^3 : ℕ) : ℝ) := by push_cast; ring
      rw [he, ENNReal.ofReal_natCast]

theorem anchor_failure_subset (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    {B : Vertex → Bool | ¬ anchorsOK H x ω {z | B z = true}} ⊆
      ⋃ b : Fin 4, {B | fillFailure (anchor H x ω b) B} := by
  intro B hB
  change ¬ (∀ C ∈ metComponents {z | B z = true} (polygon H x ω),
    ∀ b : Fin 4, anchor H x ω b ∉ fill C) at hB
  push_neg at hB
  obtain ⟨C, hC, b, hb⟩ := hB
  obtain ⟨y, hy, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
  have hbad : B y = true := by simpa only [Set.mem_ofPred_eq, decide_eq_true_eq] using
    (List.mem_filter.mp hy).2
  exact Set.mem_iUnion.mpr ⟨b, y, hbad, by simpa only [he] using hb⟩

theorem anchorTail_of_dependencies (htail : AnimalTailStatement) (hshell : ShellBoundsStatement)
    (hspan : ComponentSpanStatement) (hball : BallCountStatement) : AnchorTailStatement := by
  intro H _ x ω ν p hν hp hsmall hrare
  calc
    _ ≤ ν (⋃ b : Fin 4, {B | fillFailure (anchor H x ω b) B}) :=
      measure_mono (anchor_failure_subset H x ω)
    _ ≤ ∑ b : Fin 4, ν {B | fillFailure (anchor H x ω b) B} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _b : Fin 4,
        ENNReal.ofReal (∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) :=
      Finset.sum_le_sum fun b _ => fillFailure_tail htail hshell hspan hball
        (anchor H x ω b) ν p hν hp hsmall hrare
    _ = ENNReal.ofReal (4 * ∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num

end SFLean.Full.Routes.Fix.Reuse.RTW083

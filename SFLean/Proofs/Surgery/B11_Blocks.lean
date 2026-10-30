module

public import SFLean.Proofs.Surgery.B11_Marginal

@[expose] public section

/-! Independent check blocks and cancellation for Lemma 7.9(3). -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B11
variable {I J P : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace P]
variable (F : Fiber I J P) (hF : FiberLaws F)

theorem phi_union (S T : Finset I) (ω : I → P) :
    F.Φ (S ∪ T) ω = F.Φ S ω * F.Φ T ω := by
  have hs : F.passSet (S ∪ T) = F.passSet S ∩ F.passSet T := by
    ext z
    simp only [Fiber.passSet, Set.mem_setOf_eq, mem_union, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨hS, hT⟩ i (hi | hi)
      · exact hS i hi
      · exact hT i hi
  unfold Fiber.Φ
  rw [hs]
  by_cases hS : ω ∈ F.passSet S <;> by_cases hT : ω ∈ F.passSet T <;>
    simp [hS, hT]

theorem phi_indep (S T : Finset I) (hd : Disjoint S T)
    (hc : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ)
    (x y : I → P) (hxy : ∀ i ∉ T, x i = y i) : F.Φ S x = F.Φ S y := by
  have hs : x ∈ F.passSet S ↔ y ∈ F.passSet S := by
    have one (x y : I → P) (hxy : ∀ i ∉ T, x i = y i)
        (hx : x ∈ F.passSet S) : y ∈ F.passSet S := by
      intro i hi k hki
      by_cases hk : k ∈ T
      · rw [hc i hi k hk]; trivial
      · rw [← hxy i (disjoint_left.mp hd hi), ← hxy k hk]
        exact hx i hi k hki
    exact ⟨one x y hxy, one y x (fun i hi => (hxy i hi).symm)⟩
  unfold Fiber.Φ
  by_cases hx : x ∈ F.passSet S
  · simp [hx, hs.mp hx]
  · have hy : y ∉ F.passSet S := fun hy => hx (hs.mpr hy)
    simp [hx, hy]

include hF in
theorem checks_symm (S T : Finset I)
    (hc : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) :
    ∀ k ∈ T, ∀ i ∈ S, F.ok k i = Set.univ := by
  intro k hk i hi
  ext p
  simp only [Set.mem_univ, iff_true]
  exact (hF.2.2.2.2 i k p.2 p.1).mp (by rw [hc i hi k hk]; trivial)

theorem zs_indep_union (τ : I ≃ J) (S T : Finset I) (hd : Disjoint S T)
    (hc : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ)
    (x y : I → P) (hxy : ∀ i ∉ S ∪ T, x i = y i) : F.ZS τ S x = F.ZS τ S y := by
  unfold Fiber.ZS lmarginal
  apply lintegral_congr
  intro z
  apply phi_indep F S T hd hc
  intro i hi
  by_cases his : i ∈ S
  · simp [updateFinset, his]
  · simpa [updateFinset, his] using hxy i (by simp [his, hi])

include hF in
theorem zs_union (τ : I ≃ J) (S T : Finset I) (hd : Disjoint S T)
    (hc : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) (ω : I → P) :
    F.ZS τ (S ∪ T) ω = F.ZS τ S ω * F.ZS τ T ω := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hm := FiberHelpers.measurable_Φ F hF
  have ht := checks_symm F hF S T hc
  unfold Fiber.ZS
  rw [lmarginal_union _ _ (hm _) hd]
  have inner : lmarginal (fun i => F.K i (τ i)) T (F.Φ (S ∪ T)) =
      fun z => F.Φ S z * F.ZS τ T z := by
    funext z
    simp_rw [show F.Φ (S ∪ T) = fun x => F.Φ S x * F.Φ T x from funext (phi_union F S T)]
    exact lmarginal_mul_indep (phi_indep F S T hd hc) (hm T) z
  rw [inner]
  have hind (x y : I → P) (hxy : ∀ i ∉ S, x i = y i) :
      F.ZS τ T x = F.ZS τ T y :=
    zs_indep_union F τ T S hd.symm ht x y (fun i hi => hxy i (by simp only [mem_union, not_or] at hi; exact hi.2))
  have heq : (fun z => F.Φ S z * F.ZS τ T z) = fun z => F.ZS τ T z * F.Φ S z := by
    funext z; exact mul_comm _ _
  rw [heq, lmarginal_mul_indep hind (hm S)]
  exact mul_comm _ _

theorem zs_eq_block (τ : I ≃ J) (S T : Finset I)
    (hc : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) (ω : I → P) :
    F.ZS τ S ω = F.ZBlock τ ∅ S (S ∪ T)ᶜ ω := by
  have hp : F.passSet S = F.passBlock S (S ∪ T)ᶜ := by
    ext z
    constructor
    · intro h
      refine ⟨fun i hi k _ hki => h i hi k hki, ?_⟩
      intro i hi k hk
      apply h i hi k
      intro hki
      subst k
      simpa [hi] using hk
    · rintro ⟨hin, hout⟩ i hi k hki
      by_cases hkS : k ∈ S
      · exact hin i hi k hkS hki
      · by_cases hkT : k ∈ T
        · rw [hc i hi k hkT]; trivial
        · exact hout i hi k (by simp [hkS, hkT])
  simp [Fiber.ZS, Fiber.Φ, hp, Fiber.ZBlock, Fiber.absorbed]

theorem block_empty (τ : I ≃ J) (X : Finset I) (ω : I → P) :
    F.ZBlock τ ∅ ∅ X ω = 1 := by
  simp [Fiber.ZBlock, Fiber.passBlock]

variable {Cell Grp : Type*} [DecidableEq Cell] [DecidableEq Grp]
variable [Fintype J] [DecidableEq J]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {p : ComparisonData}

theorem zs_positive (hI : LemSurgeryInsertionPart1Statement G D F p.ηglob)
    (hS : System G D F) (hp : MassParameters p) (h2 : H2at G D F p.zlo p.zhi)
    (h3 : H3at G D F p.ηglob) (τ : I ≃ J) (S T : Finset I)
    (hc : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ)
    (hcross : ∀ i ∈ S, crossed G D i (τ i)) (ω : I → P)
    (hω : F.PermittedOn τ (S ∪ T)ᶜ ω) : 0 < F.ZS τ S ω := by
  have hsetup : InsertionSetup F τ ∅ S (S ∪ T)ᶜ ∅ ω := by
    refine ⟨by simp, by simp, ?_, empty_subset _, ?_, hω⟩
    · exact disjoint_left.mpr (by intro i hi hk; simpa [hi] using hk)
    · intro i hi; simp at hi
  have h := (hI hS hp.2.2 h3 τ ∅ S (S ∪ T)ᶜ ∅ ω hsetup).2
    (by simpa using hcross)
  have hη : 0 < (1 - p.ηglob : ℝ≥0) := by
    apply tsub_pos_iff_lt.mpr
    exact lt_of_le_of_lt hp.2.2 (by norm_num)
  have hprod : 0 < ∏ i ∈ S, F.zhat τ ∅ ω i := by
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hz := lt_of_lt_of_le (show (0 : ℝ≥0∞) < p.zlo by exact_mod_cast hp.1)
      (h2 i (τ i) (hcross i hi)).1
    exact ne_of_gt (by simpa [Fiber.zhat, Fiber.absorbed] using hz)
  rw [sdiff_empty, block_empty] at h
  rw [zs_eq_block F τ S T hc ω]
  refine lt_of_lt_of_le ?_ h.2
  have he : (((1 - p.ηglob : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast ne_of_gt hη
  simpa only [mul_one] using ENNReal.mul_pos (pow_ne_zero _ he) (ne_of_gt hprod)

end SFLean.Surgery.B11

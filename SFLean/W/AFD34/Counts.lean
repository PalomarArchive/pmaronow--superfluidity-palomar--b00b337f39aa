module

public import SFLean.W.AFD34.Geometry
public import SFLean.W.THW063.Count
public import SFLean.W.THW056.SpatialMeasurability

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD34
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

theorem nearCount_map {J : ℕ} (g : Geometry) (S : Finset (Fin J)) (s : ℝ)
    (π : Equiv.Perm (Fin J)) (X : Config J) :
    nearCount g (S.map π.toEmbedding) s X =
      nearCount g S s (fun i => X (π i)) := by
  unfold nearCount
  have he :
      ((S.filter (fun i => ∃ k ∈ S, k ≠ i ∧
        distance g (X (π i)) (X (π k)) ≤ 2*s)).map π.toEmbedding) =
      (S.map π.toEmbedding).filter (fun i => ∃ k ∈ S.map π.toEmbedding,
        k ≠ i ∧ distance g (X i) (X k) ≤ 2*s) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ⟨ha, k, hk, hka, hd⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, π k, ⟨k, hk, rfl⟩, π.injective.ne hka, hd⟩
    · rintro ⟨⟨a, ha, rfl⟩, k, ⟨b, hb, rfl⟩, hba, hd⟩
      exact ⟨a, ⟨ha, b, hb, fun h => hba (congrArg π h), hd⟩, rfl⟩
  rw [← he, Finset.card_map]

theorem nearCount_firstLabels {J j : ℕ} (hj : j ≤ J) (g : Geometry) (s : ℝ)
    (X : Config J) :
    nearCount g (firstLabels J j) s X =
      nearCount g Finset.univ s (fun i : Fin j => X (Fin.castLE hj i)) := by
  unfold nearCount
  have he :
      ((Finset.univ.filter (fun i : Fin j => ∃ k ∈ Finset.univ, k ≠ i ∧
        distance g (X (Fin.castLE hj i)) (X (Fin.castLE hj k)) ≤ 2*s)).map
          (Fin.castLEEmb hj)) =
      (firstLabels J j).filter (fun i => ∃ k ∈ firstLabels J j,
        k ≠ i ∧ distance g (X i) (X k) ≤ 2*s) := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨k, _, hka, hd⟩ := (Finset.mem_filter.mp ha).2
      apply Finset.mem_filter.mpr
      exact ⟨by simp [firstLabels], Fin.castLE hj k, by simp [firstLabels],
        fun h => hka (Fin.castLE_injective hj h), hd⟩
    · intro hi
      obtain ⟨hi, k, hk, hki, hd⟩ := Finset.mem_filter.mp hi
      have hi' : i.val < j := (Finset.mem_filter.mp hi).2
      have hk' : k.val < j := (Finset.mem_filter.mp hk).2
      apply Finset.mem_map.mpr
      refine ⟨⟨i.val, hi'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨k.val, hk'⟩, Finset.mem_univ _, ?_, hd⟩, Fin.ext rfl⟩
      intro h
      exact hki (Fin.ext (congrArg (fun a : Fin j => a.val) h))
  rw [← he, Finset.card_map]

theorem measurable_nearCount {J : ℕ} (g : Geometry) (S : Finset (Fin J)) (s : ℝ) :
    Measurable (fun X : Config J => (nearCount g S s X : ℝ)) := by
  apply (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
  apply SFLean.Full.W.THW056.measurable_filter_card
  intro i _
  simp only [Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro k
  apply (MeasurableSet.const _).inter
  apply (MeasurableSet.const _).inter
  exact measurableSet_le
    ((SFLean.Full.W.THW056.continuous_distance g).comp
      ((show Continuous (fun X : Config J => X i) from continuous_apply i).prodMk
        (show Continuous (fun X : Config J => X k) from continuous_apply k))).measurable
    measurable_const

theorem nearCount_le {J : ℕ} (g : Geometry) (S : Finset (Fin J)) (s : ℝ)
    (X : Config J) : nearCount g S s X ≤ J := by
  exact (Finset.card_filter_le ..).trans (by simpa using Finset.card_le_univ S)

theorem integrable_color_near {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {r : ℝ} (σ : State g J) (hσ : stateValid r univ σ)
    (S : Finset (Fin J)) (s : ℝ) :
    Integrable (fun X => colorFactor m S X ^ 2 * (nearCount g S s X : ℝ))
      (positionLaw σ) := by
  have := SFLean.Full.W.THW063.positionLaw_probability σ hσ
  apply (integrable_const (J : ℝ)).mono'
    (((colorFactor_continuous hm S).measurable.pow_const 2).mul
      (measurable_nearCount g S s)).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
  have hc : colorFactor m S X ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (colorFactor_abs_le_one hm S X)
  calc
    _ ≤ 1 * (nearCount g S s X : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ J := by simpa using (Nat.cast_le (α := ℝ)).mpr (nearCount_le g S s X)

theorem color_near_expect_card {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (_hm : masksValid g O m) {r : ℝ} (σ : State g J) (hσ : stateValid r univ σ)
    (S : Finset (Fin J)) (s : ℝ) :
    expect σ (fun X => colorFactor m S X ^ 2 * (nearCount g S s X : ℝ)) =
      expect σ (fun X => sectorFactor m S.card X ^ 2 *
        (nearCount g (firstLabels J S.card) s X : ℝ)) := by
  let B := firstLabels J S.card
  have hB : B.card = S.card := firstLabels_card (by simpa using Finset.card_le_univ S)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq B S hB
  have he : MeasurableEmbedding (fun X : Config J => fun i => X (π i)) := by
    convert (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π.symm).measurableEmbedding using 1
    funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  calc
    _ = ∫ X, colorFactor m B (fun i => X (π i)) ^ 2 *
        (nearCount g B s (fun i => X (π i)) : ℝ) ∂positionLaw σ := by
      apply integral_congr_ae
      apply ae_of_all
      intro X
      dsimp only
      rw [colorFactor_permute, ← nearCount_map g B s π X, hπ]
    _ = expect σ (fun X => colorFactor m B X ^ 2 * (nearCount g B s X : ℝ)) :=
      (SFLean.Full.W.THW063.positionLaw_permutation σ hσ π).integral_comp he
        (fun X : Config J => colorFactor m B X ^ 2 * (nearCount g B s X : ℝ))
    _ = _ := by simp only [B, colorFactor_firstLabels]

end SFLean.Full.W.AFD34

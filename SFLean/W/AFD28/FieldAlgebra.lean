module

public import SFLean.W.THW063.Count

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD28
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem particleSum_permutation {J : ℕ} (W : Point → ℝ)
    (π : Equiv.Perm (Fin J)) (X : Config J) :
    particleSum W (fun i => X (π i)) = particleSum W X := by
  exact Equiv.sum_comp π (fun i => W (X i))

theorem particleSum_integrable {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g J) (hσ : stateValid r O σ) {W : Point → ℝ}
    (hW : boundedField W) : Integrable (particleSum W) (positionLaw σ) := by
  have := THW063.positionLaw_probability σ hσ
  obtain ⟨M, hM, hb⟩ := hW.2
  have hmeas : Measurable (particleSum W : Config J → ℝ) := by
    exact Finset.measurable_sum _ fun i _ => hW.1.comp (measurable_pi_apply i)
  apply (integrable_const ((J : ℝ) * M)).mono' hmeas.aestronglyMeasurable
  exact ae_of_all _ fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ particleSum W X from Finset.sum_nonneg fun i _ => (hb (X i)).1)]
    calc
      particleSum W X ≤ ∑ _i : Fin J, M :=
        Finset.sum_le_sum fun i _ => (hb (X i)).2
      _ = (J : ℝ) * M := by simp

theorem subset_field_integrable {g : Geometry} {O : Set Point} {J : ℕ}
    {m : Masks} (hm : masksValid g O m) (σ : State g J) {r : ℝ}
    (hσ : stateValid r univ σ) (A : Finset (Fin J)) {W : Point → ℝ}
    (hW : boundedField W) :
    Integrable (fun X => THW063.subsetMask m A X * particleSum W X) (positionLaw σ) := by
  apply (particleSum_integrable σ hσ hW).bdd_mul
    (THW063.subsetMask_measurable hm A).aestronglyMeasurable
  exact ae_of_all _ fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (THW063.subsetMask_bounds hm A X).1]
    exact (THW063.subsetMask_bounds hm A X).2

theorem sector_field_integrable {g : Geometry} {O : Set Point} {J : ℕ}
    {m : Masks} (hm : masksValid g O m) (σ : State g J) {r : ℝ}
    (hσ : stateValid r univ σ) (k : ℕ) {W : Point → ℝ} (hW : boundedField W) :
    Integrable (fun X => sectorFactor m k X ^ 2 * particleSum W X) (positionLaw σ) := by
  simpa only [THW063.sectorFactor_sq] using
    subset_field_integrable hm σ hσ (Finset.univ.filter (fun i : Fin J => i.val < k)) hW

theorem subset_field_expect {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) (m : Masks)
    (A : Finset (Fin J)) (W : Point → ℝ) :
    expect σ (fun X => THW063.subsetMask m A X * particleSum W X) =
      expect σ (fun X => sectorFactor m A.card X ^ 2 * particleSum W X) := by
  let B := Finset.univ.filter (fun i : Fin J => i.val < A.card)
  have hB : B.card = A.card := by
    rw [Fin.card_filter_val_lt, min_eq_right]
    simpa using Finset.card_le_univ A
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq B A hB
  have hfun : (fun X => THW063.subsetMask m A X * particleSum W X) =
      fun X => THW063.subsetMask m B (fun i => X (π i)) *
        particleSum W (fun i => X (π i)) := by
    funext X
    rw [← hπ, THW063.subsetMask_map, particleSum_permutation]
  rw [expect, hfun]
  have he : MeasurableEmbedding (fun X : Config J => fun i => X (π i)) := by
    convert (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π.symm).measurableEmbedding using 1
    funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [(THW063.positionLaw_permutation σ hσ π).integral_comp he
    (fun X => THW063.subsetMask m B X * particleSum W X)]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by dsimp only; rw [THW063.sectorFactor_sq]

theorem sector_field_partition {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (hσ : stateValid r univ σ) {W : Point → ℝ} (hW : boundedField W) :
    (∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
      expect σ (fun X => sectorFactor m j.val X ^ 2 * particleSum W X)) =
      expect σ (particleSum W) := by
  have he := fun A : Finset (Fin J) => subset_field_expect σ hσ m A W
  have hsum : (∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
      expect σ (fun X => THW063.subsetMask m A X * particleSum W X)) =
      ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
        expect σ (fun X => sectorFactor m j.val X ^ 2 * particleSum W X) := by
    simp_rw [he]
    rw [Finset.sum_powerset_apply_card
      (fun k : ℕ => expect σ (fun X => sectorFactor m k X ^ 2 * particleSum W X))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range
      (fun k => (Nat.choose J k : ℝ) *
        expect σ (fun X => sectorFactor m k X ^ 2 * particleSum W X)) (J+1)).symm
  rw [← hsum]
  simp only [expect]
  rw [← integral_finsetSum _ (fun A _ => subset_field_integrable hm σ hσ A hW)]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    dsimp only
    rw [← Finset.sum_mul]
    have hp := (THW063.subset_partition_moments
      (fun i : Fin J => m.inside (X i)^2) (fun i => m.outside (X i)^2)
      (fun i => hm.2.2.2.1 (X i)) Finset.univ).1
    change (∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
      THW063.subsetFactor (fun i => m.inside (X i)^2)
        (fun i => m.outside (X i)^2) A) * particleSum W X = _
    rw [show (∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
      THW063.subsetFactor (fun i => m.inside (X i)^2)
        (fun i => m.outside (X i)^2) A) = 1 from hp, one_mul]

end SFLean.Full.W.AFD28

module

public import SFLean.W.THW063.Entropy
public import SFLean.W.THW063.StateSymmetry
public import SFLean.W.THW063.Combinatorics
public import Mathlib.Data.Fintype.Fin

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW063
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def subsetMask {J : ℕ} (m : Masks) (A : Finset (Fin J)) (X : Config J) : ℝ :=
  subsetFactor (fun i => m.inside (X i)^2) (fun i => m.outside (X i)^2) A

lemma subsetMask_measurable {g : Geometry} {O : Set Point} {J : ℕ} {m : Masks}
    (hm : masksValid g O m) (A : Finset (Fin J)) : Measurable (subsetMask m A) := by
  obtain ⟨L, hi, ho⟩ := hm.1
  have hi' := hi.continuous.measurable
  have ho' := ho.continuous.measurable
  unfold subsetMask subsetFactor
  apply Finset.measurable_prod
  intro i _
  split_ifs <;> fun_prop

lemma subsetMask_bounds {g : Geometry} {O : Set Point} {J : ℕ} {m : Masks}
    (hm : masksValid g O m) (A : Finset (Fin J)) (X : Config J) :
    0 ≤ subsetMask m A X ∧ subsetMask m A X ≤ 1 := by
  have h (i : Fin J) : 0 ≤ (if i ∈ A then m.inside (X i)^2 else m.outside (X i)^2) ∧
      (if i ∈ A then m.inside (X i)^2 else m.outside (X i)^2) ≤ 1 := by
    have he := hm.2.2.2.1 (X i)
    split_ifs <;> constructor <;> nlinarith [sq_nonneg (m.inside (X i)), sq_nonneg (m.outside (X i))]
  unfold subsetMask subsetFactor
  exact ⟨Finset.prod_nonneg (fun i _ => (h i).1),
    Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

lemma subsetMask_integrable {g : Geometry} {O : Set Point} {J : ℕ} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) {r : ℝ} (hσ : stateValid r univ σ)
    (A : Finset (Fin J)) : Integrable (subsetMask m A) (positionLaw σ) := by
  have := positionLaw_probability σ hσ
  apply (integrable_const (1 : ℝ)).mono' (subsetMask_measurable hm A).aestronglyMeasurable
  exact ae_of_all _ (fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (subsetMask_bounds hm A X).1]
    exact (subsetMask_bounds hm A X).2)

lemma subsetMask_map {J : ℕ} (m : Masks) (A : Finset (Fin J))
    (π : Equiv.Perm (Fin J)) (X : Config J) :
    subsetMask m (A.map π.toEmbedding) X = subsetMask m A (fun i => X (π i)) := by
  unfold subsetMask subsetFactor
  rw [← Equiv.prod_comp π (fun i => if i ∈ A.map π.toEmbedding then m.inside (X i)^2 else m.outside (X i)^2)]
  apply Finset.prod_congr rfl
  intro i _
  simp

lemma sectorFactor_sq {J : ℕ} (m : Masks) (k : ℕ) (X : Config J) :
    sectorFactor m k X ^ 2 = subsetMask m (Finset.univ.filter (fun i : Fin J => i.val < k)) X := by
  unfold sectorFactor subsetMask subsetFactor
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> rfl

lemma subsetMask_expect {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) (m : Masks) (A : Finset (Fin J))
    (_hA : Integrable (subsetMask m A) (positionLaw σ)) :
    expect σ (subsetMask m A) = expect σ (fun X => sectorFactor m A.card X ^ 2) := by
  let B := Finset.univ.filter (fun i : Fin J => i.val < A.card)
  have hB : B.card = A.card := by
    rw [Fin.card_filter_val_lt, min_eq_right]
    simpa using Finset.card_le_univ A
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq B A hB
  have hfun : subsetMask m A = fun X => subsetMask m B (fun i => X (π i)) := by
    funext X
    rw [← hπ, subsetMask_map]
  rw [expect, hfun]
  have he : MeasurableEmbedding (fun X : Config J => fun i => X (π i)) := by
    convert (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π.symm).measurableEmbedding using 1
    funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [(positionLaw_permutation σ hσ π).integral_comp he]
  apply integral_congr_ae
  exact ae_of_all _ (fun X => (sectorFactor_sq m A.card X).symm)

lemma color_count_integrable (p : Parameters) (J : ℕ) (O : Set Point) (m : Masks)
    (σ : State p.geometry J) (hm : masksValid p.geometry O m)
    (hσ : stateValid (radius p) univ σ) :
    Integrable (particleSum (fun x => m.inside x^2)) (positionLaw σ) := by
  have h := integrable_finsetSum (Finset.univ : Finset (Fin J)).powerset
    (fun A _ => (subsetMask_integrable hm σ hσ A).const_mul (A.card : ℝ))
  apply h.congr
  apply ae_of_all
  intro X
  exact (subset_partition_moments
    (fun i : Fin J => m.inside (X i)^2) (fun i => m.outside (X i)^2)
    (fun i => hm.2.2.2.1 (X i)) Finset.univ).2

lemma color_count_mean (p : Parameters) (J : ℕ) (O : Set Point) (m : Masks)
    (σ : State p.geometry J) (l : LocalizationData p.geometry J)
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hl : localizationRelation σ m l) :
    (∑ j, (j.val : ℝ)*l.weight j) = expect σ (particleSum (fun x => m.inside x ^ 2)) := by
  have hsum : (∑ j : Fin (J+1), (j.val : ℝ)*l.weight j) =
      ∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
        (A.card : ℝ) * expect σ (subsetMask m A) := by
    have he (A : Finset (Fin J)) :=
      subsetMask_expect σ hσ m A (subsetMask_integrable hm σ hσ A)
    simp_rw [he]
    rw [Finset.sum_powerset_apply_card (fun k : ℕ => (k : ℝ) * expect σ (fun X => sectorFactor m k X^2))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [hl.1 j]
    ring
  rw [hsum]
  simp_rw [expect, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun A _ => (subsetMask_integrable hm σ hσ A).const_mul _)]
  apply integral_congr_ae
  apply ae_of_all
  intro X
  exact (subset_partition_moments
    (fun i : Fin J => m.inside (X i)^2) (fun i => m.outside (X i)^2)
    (fun i => hm.2.2.2.1 (X i)) Finset.univ).2

theorem ColorCountStatement_holds (p : Parameters) :
    SFLean.Full.Thermal.Spatial.ColorCountStatement p := by
  intro J O m σ l hm hσ hl hv
  exact ⟨color_count_mean p J O m σ l hm hσ hl, color_entropy_bound p l hv⟩

end SFLean.Full.W.THW063

module

public import SFLean.W.AFD3301.ColorCombinatorics
public import SFLean.Full.Contrib.AFD3301.InsideLaw

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open Contrib.AFD33 Contrib.AFD3301
open SFLean.Full.W.AFD33

def prefixLabels (J k : ℕ) : Finset (Fin J) :=
  Finset.univ.filter (fun i => i.val < k)

def prefixPairTest {J : ℕ} (m : Masks) (F : Point × Point → ℝ)
    (k : ℕ) (X : Config J) : ℝ :=
  sectorFactor m k X ^ 2 * selectedPairs F (prefixLabels J k) X

theorem sum_prefixLabels {J k : ℕ} (hk : k ≤ J) (f : Fin J → ℝ) :
    (∑ i ∈ prefixLabels J k, f i) = ∑ i : Fin k, f (Fin.castLE hk i) := by
  symm
  refine Finset.sum_bij (fun i _ => Fin.castLE hk i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i _ k _ he
    exact Fin.ext (congrArg (fun z : Fin J => z.val) he)
  · intro i hi
    exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    rfl

theorem selectedPairs_prefix {J : ℕ} (j : Fin (J+1)) (F : Point × Point → ℝ)
    (X : Config J) :
    selectedPairs F (prefixLabels J j.val) X = orderedPairs F (initialConfig j X) := by
  unfold selectedPairs orderedPairs initialConfig
  rw [sum_prefixLabels (Nat.le_of_lt_succ j.isLt)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_prefixLabels (Nat.le_of_lt_succ j.isLt)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_eq, Fin.castLE_inj]

theorem subsetPair_expect_prefix {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) (m : Masks)
    (F : Point × Point → ℝ) (A : Finset (Fin J)) :
    expect σ (fun X => THW063.subsetMask m A X * selectedPairs F A X) =
      expect σ (prefixPairTest m F A.card) := by
  let B := prefixLabels J A.card
  have hB : B.card = A.card := by
    dsimp [B]
    rw [prefixLabels, Fin.card_filter_val_lt, min_eq_right]
    simpa using Finset.card_le_univ A
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq B A hB
  have hfun : (fun X => THW063.subsetMask m A X * selectedPairs F A X) =
      fun X => THW063.subsetMask m B (fun i => X (π i)) *
        selectedPairs F B (fun i => X (π i)) := by
    funext X
    rw [← hπ, THW063.subsetMask_map, selectedPairs_map]
  rw [expect, hfun]
  have he : MeasurableEmbedding (fun X : Config J => fun i => X (π i)) := by
    convert (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π.symm).measurableEmbedding using 1
    funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [(THW063.positionLaw_permutation σ hσ π).integral_comp he
    (fun X => THW063.subsetMask m B X * selectedPairs F B X)]
  apply integral_congr_ae
  exact ae_of_all _ (fun X => by rw [prefixPairTest, THW063.sectorFactor_sq]; rfl)

theorem ColorOrderedPairMomentStatement_of_insideLaw
    (hinside : ColorInsidePositionLawStatement) : ColorOrderedPairMomentStatement := by
  intro p hp J O m σ l hm hσ hk hl hloc F hF hb
  have hsector (j : Fin (J+1)) :
      l.weight j * expect (l.inside j) (orderedPairs F) =
        (Nat.choose J j.val : ℝ) * expect σ (prefixPairTest m F j.val) := by
    have he := hinside p hp J O m σ l hm hσ hk hl hloc j (orderedPairs F)
      ((j.val : ℝ)^2) (sq_nonneg _) (measurable_orderedPairs hF) (orderedPairs_bounds hb)
    convert he using 1
    congr 2
    funext X
    exact congrArg (fun t => sectorFactor m j.val X ^ 2 * t) (selectedPairs_prefix j F X)
  have hsum : (∑ j, l.weight j * expect (l.inside j) (orderedPairs F)) =
      ∑ A ∈ (Finset.univ : Finset (Fin J)).powerset,
        expect σ (fun X => THW063.subsetMask m A X * selectedPairs F A X) := by
    simp_rw [subsetPair_expect_prefix σ hσ m F]
    rw [Finset.sum_powerset_apply_card (fun k => expect σ (prefixPairTest m F k))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => hsector j
  rw [hsum]
  unfold expect
  rw [← integral_finsetSum _ (fun A _ => integrable_subsetPairs hm hσ hF hb A)]
  apply integral_congr_ae
  exact ae_of_all _ (subset_pair_identity m hm.2.2.2.1 F)


end SFLean.Full.W.AFD3301

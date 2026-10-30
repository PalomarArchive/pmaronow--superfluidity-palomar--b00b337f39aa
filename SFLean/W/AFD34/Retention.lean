module

public import SFLean.W.AFD34.ZeroWeight

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD34
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

theorem integrable_localizedClose {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) (A : Finset Site) (s : ℝ) :
    Integrable (localizedClose g A s) (positionLaw σ) := by
  have := SFLean.Full.W.THW063.positionLaw_probability σ hσ
  apply (integrable_const (J : ℝ)).mono'
    (SFLean.Full.W.THW056.measurable_localizedClose g A s).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  unfold localizedClose
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin J)) _).trans
    (by simp : (Finset.univ : Finset (Fin J)).card ≤ J)

theorem expect_localizedClose_le_color_sum {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) (A : Finset Site)
    (hA : A.Nonempty) {h s : ℝ} (hh : 8 ≤ h) (hs : 2*s ≤ 1)
    {O : Set Point} {m : Masks} (hm : masksValid g O m)
    (hplateau : ∀ x, distanceTo g A x ≤ h → m.inside x = 1) :
    expect σ (localizedClose g A s) ≤
      ∑ S : Finset (Fin J),
        expect σ (fun X => colorFactor m S X ^ 2 * (nearCount g S s X : ℝ)) := by
  calc
    _ ≤ ∫ X, ∑ S : Finset (Fin J),
        colorFactor m S X ^ 2 * (nearCount g S s X : ℝ) ∂positionLaw σ := by
      apply integral_mono (integrable_localizedClose σ hσ A s)
        (integrable_finsetSum _ (fun S _ => integrable_color_near hm σ hσ S s))
      exact localizedClose_le_color_sum A hA hh hs hm hplateau
    _ = _ := integral_finsetSum _ (fun S _ => integrable_color_near hm σ hσ S s)

theorem color_near_sum_by_size {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (s : ℝ) :
    (∑ S : Finset (Fin J),
      expect σ (fun X => colorFactor m S X ^ 2 * (nearCount g S s X : ℝ))) =
    ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
      expect σ (fun X => sectorFactor m j.val X ^ 2 *
        (nearCount g (firstLabels J j.val) s X : ℝ)) := by
  calc
    _ = ∑ S ∈ (Finset.univ : Finset (Fin J)).powerset,
        expect σ (fun X => sectorFactor m S.card X ^ 2 *
          (nearCount g (firstLabels J S.card) s X : ℝ)) := by
      simp only [Finset.powerset_univ]
      exact Finset.sum_congr rfl (fun S _ => color_near_expect_card hm σ hσ S s)
    _ = _ := by
      rw [Finset.sum_powerset_apply_card (fun k : ℕ =>
        expect σ (fun X => sectorFactor m k X ^ 2 *
          (nearCount g (firstLabels J k) s X : ℝ)))]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range]

theorem ColorCloseRetentionStatement_of_observables
    (hobs : SFLean.Full.Contrib.AFD34.InsideObservableStatement) :
    SFLean.Full.Contrib.AFD.ColorCloseRetentionStatement := by
  intro q b hp J A h Cmask O m σ l hA _hhA hh hm hσ hk hl hv
  have hs : 2 * scale (SFLean.Full.Contrib.AFD.energy q) b ≤ 1 := by
    have hs' := hp.2.2.2.2.2.2.2
    change scale (SFLean.Full.Contrib.AFD.energy q) b < 1/2 at hs'
    linarith
  calc
    _ ≤ ∑ S : Finset (Fin J), expect σ (fun X => colorFactor m S X ^ 2 *
        (nearCount (SFLean.Full.Contrib.AFD.energy q).geometry S
          (scale (SFLean.Full.Contrib.AFD.energy q) b) X : ℝ)) :=
      expect_localizedClose_le_color_sum σ hσ A hA hh hs hm.2.1 hm.2.2.2.1
    _ = ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) * expect σ (fun X =>
        sectorFactor m j.val X ^ 2 *
          (nearCount (SFLean.Full.Contrib.AFD.energy q).geometry (firstLabels J j.val)
            (scale (SFLean.Full.Contrib.AFD.energy q) b) X : ℝ)) :=
      color_near_sum_by_size σ hσ hm.2.1 _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [inside_observable_all hobs q hp.1 J O m σ l hm.2.1 hσ hk hl hv j
        (fun X => (nearCount _ Finset.univ _ X : ℝ)) (measurable_nearCount _ _ _)
        ⟨j.val, fun X => by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast nearCount_le _ Finset.univ _ X⟩]
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro X
      dsimp only
      rw [nearCount_firstLabels (Nat.le_of_lt_succ j.isLt)]

end SFLean.Full.W.AFD34

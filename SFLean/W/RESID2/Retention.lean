module

public import SFLean.W.AFD33.Retention
public import SFLean.W.AFD3301.PairMoment
public import SFLean.W.AFD34.Retention
public import SFLean.Full.Contrib.ACAL50.Retention

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID2
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.AFD33
open SFLean.Full.W.THW071
open SFLean.Full.Contrib.AFD33

theorem cell_distance_le_one (g : Geometry) (hg : geometryValid g) (x : Point) :
    distance g x (sitePoint (cellIndex g x)) ≤ 1 := by
  cases g with
  | torus L =>
    obtain ⟨K, _, hK⟩ := hg.1
    exact torus_distance_cellIndex_le_one L hK x
  | container U =>
    unfold distance
    apply Real.sqrt_le_one.mpr
    calc
      _ ≤ ∑ _c : Fin 3, (1/4 : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        have hl := Int.floor_le (x c + 1/2)
        have hu := Int.lt_floor_add_one (x c + 1/2)
        change (x c - (⌊x c + 1/2⌋ : ℤ)) ^ 2 ≤ 1/4
        nlinarith
      _ ≤ 1 := by norm_num

theorem shell_inside_eq_one_of_cell (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : A.Nonempty) (h Cmask : ℝ) (O : Set Point) (m : Masks)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 g A h Cmask O m) (x : Point)
    (hx : distanceTo g A (sitePoint (cellIndex g x)) + 1 ≤ h) :
    m.inside x = 1 := by
  apply hm.2.2.2.1
  have ht := AFD34.distanceTo_triangle g A hA x (sitePoint (cellIndex g x))
  have hc := cell_distance_le_one g hg x
  linarith

theorem shellPairKernel_le_inside (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : A.Nonempty) (h Cmask : ℝ) (O : Set Point) (m : Masks)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 g
      A h Cmask O m) (z : Point × Point) :
    shellCellWeight g A h
        (cellIndex g z.1) *
        cellPairKernel g z ≤
      insidePairKernel m (cellPairKernel g) z := by
  by_cases hc : cellIndex g z.1 =
      cellIndex g z.2
  · by_cases hh : distanceTo g A
        (sitePoint (cellIndex g z.1)) + 1 ≤ h
    · have hx := shell_inside_eq_one_of_cell g hg A hA h Cmask O m hm z.1 hh
      have hy := shell_inside_eq_one_of_cell g hg A hA h Cmask O m hm z.2 (by rwa [← hc])
      simp only [shellCellWeight, cellPairKernel, insidePairKernel, ite_eq_left hh,
        ite_eq_left hc, hx, hy, one_pow, one_mul, le_refl]
    · simpa only [shellCellWeight, ite_eq_right hh, zero_mul] using
        (insidePairKernel_bounds hm.2.1 (cellPairKernel_bounds _) z).1
  · simp [cellPairKernel, insidePairKernel, hc]

theorem shell_pairs_pointwise (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : A.Nonempty) (h Cmask : ℝ) (O : Set Point) (m : Masks)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 g
      A h Cmask O m) {J : ℕ} (X : Config J) :
    cellWeightPairs g
        (shellCellWeight g A h) X ≤
      orderedPairs (insidePairKernel m (cellPairKernel g)) X := by
  rw [cellWeightPairs_eq_orderedPairs]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact shellPairKernel_le_inside g hg A hA h Cmask O m hm (X i, X k)
  · rfl

theorem ColorCellRetentionStatement_holds :
    SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement := by
  have hpair := AFD3301.ColorOrderedPairMomentStatement_holds
  intro p hp J A h Cmask O m σ l hA _hv _hh hm hσ hk hl hloc
  have hsource : Integrable
      (cellWeightPairs p.geometry
        (shellCellWeight p.geometry A h)) (positionLaw σ) := by
    have he := integrable_orderedPairs hσ
      (measurable_shellPairKernel p.geometry A h)
      (shellPairKernel_bounds p.geometry A h)
    exact he.congr (ae_of_all _ (fun X =>
      (cellWeightPairs_eq_orderedPairs _ _ X).symm))
  have htarget := integrable_orderedPairs hσ
    (measurable_insidePairKernel hm.2.1
      (measurable_cellPairKernel p.geometry))
    (insidePairKernel_bounds hm.2.1 (cellPairKernel_bounds _))
  have hle : expect σ (cellWeightPairs p.geometry
      (shellCellWeight p.geometry A h)) ≤
      expect σ (orderedPairs (insidePairKernel m
        (cellPairKernel p.geometry))) :=
    integral_mono hsource htarget (shell_pairs_pointwise p.geometry hp.1 A hA h Cmask O m hm)
  have heq := hpair p hp J O m σ l hm.2.1 hσ hk hl hloc
    (cellPairKernel p.geometry)
    (measurable_cellPairKernel _) (cellPairKernel_bounds _)
  have hfun (j : Fin (J+1)) :
      orderedPairs (cellPairKernel p.geometry) =
        pairCount (j := j.val) p.geometry Finset.univ := by
    funext X
    exact (pairCount_eq_orderedPairs _ X).symm
  simp_rw [hfun] at heq
  exact hle.trans_eq heq.symm

theorem ColorCloseRetentionStatement_holds :
    SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement := by
  intro p b hp J A h Cmask O m σ l hA _hAv hh hm hσ hk hl hv
  have hs : 2 * scale p b ≤ 1 := by
    have hs' := hp.2.2.2.2.2.2.2
    change scale p b < 1/2 at hs'
    linarith
  calc
    _ ≤ ∑ S : Finset (Fin J), expect σ (fun X => colorFactor m S X ^ 2 *
        (nearCount p.geometry S (scale p b) X : ℝ)) :=
      AFD34.expect_localizedClose_le_color_sum σ hσ A hA hh hs hm.2.1 hm.2.2.2.1
    _ = ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) * expect σ (fun X =>
        sectorFactor m j.val X ^ 2 *
          (nearCount p.geometry (firstLabels J j.val) (scale p b) X : ℝ)) :=
      AFD34.color_near_sum_by_size σ hσ hm.2.1 _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have he := AFD3301.ColorInsidePositionLawStatement_holds p hp.1 J O m σ l
        hm.2.1 hσ hk hl hv j (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))
        (j.val : ℝ) (Nat.cast_nonneg _) (AFD34.measurable_nearCount _ _ _)
        (fun X => ⟨Nat.cast_nonneg _, by exact_mod_cast AFD34.nearCount_le _ Finset.univ _ X⟩)
      rw [he]
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro X
      dsimp only [SFLean.Full.Contrib.AFD3301.initialConfig]
      rw [AFD34.nearCount_firstLabels (Nat.le_of_lt_succ j.isLt)]
      rfl

end SFLean.Full.W.RESID2

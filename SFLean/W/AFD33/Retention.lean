module

public import SFLean.W.AFD33.Geometry
public import SFLean.W.AFD33.Counts

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD33
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open Contrib.AFD33

def shellCellWeight (g : Geometry) (A : Finset Site) (h : ℝ) (v : Site) : ℝ :=
  if distanceTo g A (sitePoint v) + 1 ≤ h then 1 else 0

theorem shellCellWeight_bounds (g : Geometry) (A : Finset Site) (h : ℝ) (v : Site) :
    0 ≤ shellCellWeight g A h v ∧ shellCellWeight g A h v ≤ 1 := by
  unfold shellCellWeight
  split_ifs <;> norm_num

theorem measurable_shellPairKernel (g : Geometry) (A : Finset Site) (h : ℝ) :
    Measurable (fun z : Point × Point =>
      shellCellWeight g A h (cellIndex g z.1) * cellPairKernel g z) := by
  exact ((measurable_of_countable (shellCellWeight g A h)).comp
    ((THW045.measurable_cellIndex g).comp measurable_fst)).mul
      (measurable_cellPairKernel g)

theorem shellPairKernel_bounds (g : Geometry) (A : Finset Site) (h : ℝ)
    (z : Point × Point) :
    0 ≤ shellCellWeight g A h (cellIndex g z.1) * cellPairKernel g z ∧
      shellCellWeight g A h (cellIndex g z.1) * cellPairKernel g z ≤ 1 := by
  have hc := shellCellWeight_bounds g A h (cellIndex g z.1)
  have hp := cellPairKernel_bounds g z
  have hprod := mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hp.2)
  exact ⟨mul_nonneg hc.1 hp.1, by nlinarith⟩

theorem measurable_insidePairKernel {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {F : Point × Point → ℝ} (hF : Measurable F) :
    Measurable (insidePairKernel m F) := by
  obtain ⟨L, hi, _⟩ := hm.1
  exact (((hi.continuous.measurable.comp measurable_fst).pow_const 2).mul
    ((hi.continuous.measurable.comp measurable_snd).pow_const 2)).mul hF

theorem insidePairKernel_bounds {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {F : Point × Point → ℝ}
    (hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (z : Point × Point) :
    0 ≤ insidePairKernel m F z ∧ insidePairKernel m F z ≤ 1 := by
  have hx := hm.2.2.2.1 z.1
  have hy := hm.2.2.2.1 z.2
  have hi : m.inside z.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (m.outside z.1)]
  have hj : m.inside z.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (m.outside z.2)]
  have hp : m.inside z.1 ^ 2 * m.inside z.2 ^ 2 ≤ 1 := by
    calc
      _ ≤ 1 * m.inside z.2 ^ 2 := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      _ ≤ 1 := by simpa using hj
  constructor
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hF z).1
  · unfold insidePairKernel
    calc
      _ ≤ 1 * F z := mul_le_mul_of_nonneg_right hp (hF z).1
      _ ≤ 1 := by simpa using (hF z).2

theorem shellPairKernel_le_inside (q : Contrib.SUPT.Job) (A : Finset Site)
    (hA : A.Nonempty) (h Cmask : ℝ) (O : Set Point) (m : Masks)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 (Contrib.AFD.energy q).geometry
      A h Cmask O m) (z : Point × Point) :
    shellCellWeight (Contrib.AFD.energy q).geometry A h
        (cellIndex (Contrib.AFD.energy q).geometry z.1) *
        cellPairKernel (Contrib.AFD.energy q).geometry z ≤
      insidePairKernel m (cellPairKernel (Contrib.AFD.energy q).geometry) z := by
  by_cases hc : cellIndex (Contrib.AFD.energy q).geometry z.1 =
      cellIndex (Contrib.AFD.energy q).geometry z.2
  · by_cases hh : distanceTo (Contrib.AFD.energy q).geometry A
        (sitePoint (cellIndex (Contrib.AFD.energy q).geometry z.1)) + 1 ≤ h
    · have hx := shell_inside_eq_one_of_cell q A hA h Cmask O m hm z.1 hh
      have hy := shell_inside_eq_one_of_cell q A hA h Cmask O m hm z.2 (by rwa [← hc])
      simp only [shellCellWeight, cellPairKernel, insidePairKernel, ite_eq_left hh,
        ite_eq_left hc, hx, hy, one_pow, one_mul, le_refl]
    · simpa only [shellCellWeight, ite_eq_right hh, zero_mul] using
        (insidePairKernel_bounds hm.2.1 (cellPairKernel_bounds _) z).1
  · simp [cellPairKernel, insidePairKernel, hc]

theorem shell_pairs_pointwise (q : Contrib.SUPT.Job) (A : Finset Site)
    (hA : A.Nonempty) (h Cmask : ℝ) (O : Set Point) (m : Masks)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 (Contrib.AFD.energy q).geometry
      A h Cmask O m) {J : ℕ} (X : Config J) :
    cellWeightPairs (Contrib.AFD.energy q).geometry
        (shellCellWeight (Contrib.AFD.energy q).geometry A h) X ≤
      orderedPairs (insidePairKernel m (cellPairKernel (Contrib.AFD.energy q).geometry)) X := by
  rw [cellWeightPairs_eq_orderedPairs]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact shellPairKernel_le_inside q A hA h Cmask O m hm (X i, X k)
  · rfl

theorem ColorCellRetentionStatement_of_pairMoment
    (hpair : ColorOrderedPairMomentStatement) : Contrib.AFD.ColorCellRetentionStatement := by
  intro q hp J A h Cmask O m σ l hA _hv _hh hm hσ hk hl hloc
  have hsource : Integrable
      (cellWeightPairs (Contrib.AFD.energy q).geometry
        (shellCellWeight (Contrib.AFD.energy q).geometry A h)) (positionLaw σ) := by
    have he := integrable_orderedPairs hσ
      (measurable_shellPairKernel (Contrib.AFD.energy q).geometry A h)
      (shellPairKernel_bounds (Contrib.AFD.energy q).geometry A h)
    exact he.congr (ae_of_all _ (fun X =>
      (cellWeightPairs_eq_orderedPairs _ _ X).symm))
  have htarget := integrable_orderedPairs hσ
    (measurable_insidePairKernel hm.2.1
      (measurable_cellPairKernel (Contrib.AFD.energy q).geometry))
    (insidePairKernel_bounds hm.2.1 (cellPairKernel_bounds _))
  have hle : expect σ (cellWeightPairs (Contrib.AFD.energy q).geometry
      (shellCellWeight (Contrib.AFD.energy q).geometry A h)) ≤
      expect σ (orderedPairs (insidePairKernel m
        (cellPairKernel (Contrib.AFD.energy q).geometry))) :=
    integral_mono hsource htarget (shell_pairs_pointwise q A hA h Cmask O m hm)
  have heq := hpair (Contrib.AFD.energy q) hp J O m σ l hm.2.1 hσ hk hl hloc
    (cellPairKernel (Contrib.AFD.energy q).geometry)
    (measurable_cellPairKernel _) (cellPairKernel_bounds _)
  have hfun (j : Fin (J+1)) :
      orderedPairs (cellPairKernel (Contrib.AFD.energy q).geometry) =
        pairCount (j := j.val) (Contrib.AFD.energy q).geometry Finset.univ := by
    funext X
    exact (pairCount_eq_orderedPairs _ X).symm
  simp_rw [hfun] at heq
  exact hle.trans_eq heq.symm

end SFLean.Full.W.AFD33

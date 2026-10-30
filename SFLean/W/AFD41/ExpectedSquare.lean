module

public import SFLean.W.AFD41.Observables

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD41
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem sum_scalar_square (g : Geometry) (A : Finset Site) {j : ℕ} (X : Config j)
    (a R K D : ℝ) (ha : 0 ≤ a / D)
    (hw : Summable (siteWeight g A))
    (hscalar : ∀ n : ℝ, 0 ≤ n → R * Real.exp 1 * n - K * D ≤ a / D * n * (n-1)) :
    R * Real.exp 1 * (∑' v, siteWeight g A v * (cellCount g Finset.univ v X : ℝ)) -
      K * D * (∑' v, siteWeight g A v) ≤ a / D * weightedPairs g A X := by
  have hn := summable_cell_weight g X (siteWeight g A)
  have hp := summable_pair_weight g X (siteWeight g A)
  have hl : Summable (fun v => siteWeight g A v *
      (R * Real.exp 1 * (cellCount g Finset.univ v X : ℝ) - K * D)) := by
    convert (hn.mul_left (R * Real.exp 1)).sub (hw.mul_left (K * D)) using 1
    ext v
    ring
  have hr : Summable (fun v => siteWeight g A v *
      (a / D * (cellCount g Finset.univ v X : ℝ) *
        ((cellCount g Finset.univ v X : ℝ)-1))) := by
    convert hp.mul_left (a / D) using 1
    ext v
    ring
  have hs := hl.tsum_le_tsum (fun v =>
    mul_le_mul_of_nonneg_left (hscalar _ (by positivity)) (siteWeight_nonneg g A v)) hr
  have hleft : (∑' v, siteWeight g A v *
      (R * Real.exp 1 * (cellCount g Finset.univ v X : ℝ) - K * D)) =
      R * Real.exp 1 * (∑' v, siteWeight g A v * (cellCount g Finset.univ v X : ℝ)) -
        K * D * (∑' v, siteWeight g A v) := by
    calc
      _ = ∑' v, ((R * Real.exp 1) *
          (siteWeight g A v * (cellCount g Finset.univ v X : ℝ)) -
          (K * D) * siteWeight g A v) := tsum_congr (fun _ => by ring)
      _ = _ := by rw [(hn.mul_left _).tsum_sub (hw.mul_left _), tsum_mul_left, tsum_mul_left]
  have hright : (∑' v, siteWeight g A v *
      (a / D * (cellCount g Finset.univ v X : ℝ) *
        ((cellCount g Finset.univ v X : ℝ)-1))) =
      a / D * (∑' v, siteWeight g A v * (cellCount g Finset.univ v X : ℝ) *
        ((cellCount g Finset.univ v X : ℝ)-1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun _ => by ring)
  have hcut : (∑' v, siteWeight g A v * (cellCount g Finset.univ v X : ℝ) *
      ((cellCount g Finset.univ v X : ℝ)-1)) ≤ weightedPairs g A X := by
    apply hp.tsum_le_tsum _ (summable_pair_weight g X _)
    intro v
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (siteWeight_le_exp g A v) (cell_pair_nonneg g v X)
  rw [hleft, hright] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hcut ha)

theorem ExpectedSquareStatement_holds : SFLean.Full.Contrib.AFD.ExpectedSquareStatement := by
  intro hlattice hscalar a B E ha
  obtain ⟨L, hL, hlattice⟩ := hlattice
  let R : ℝ := |B| + 1
  let K : ℝ := (a + |R * Real.exp 1| + 1)^2 / (4*a) + max (0 : ℝ) 0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C : ℝ := K*L + max E 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p hp hD A hA hv j σ hσ _hk
  let := THW023.positionLaw_probability σ hσ
  have hw := hlattice p.geometry hp.1 A hA hv
  have hDp : 0 < density p := by linarith
  have hcard : 0 ≤ (A.card : ℝ) := by positivity
  have hpoint (X : Config j) :
      weightedCount p.geometry A X - C*density p*(A.card : ℝ) ≤
        a/density p*weightedPairs p.geometry A X -
          B*weightedCount p.geometry A X - E*(A.card : ℝ) := by
    have hs := sum_scalar_square p.geometry A X a R K (density p)
      (by positivity) hw.1 (fun n hn => by
        have h := hscalar a (R * Real.exp 1) 0 ha (density p) n hD
        change n - K * density p ≤ _ at h
        linarith)
    have hcmp : (B+1) * weightedCount p.geometry A X ≤
        R * Real.exp 1 * (∑' v, siteWeight p.geometry A v *
          (cellCount p.geometry Finset.univ v X : ℝ)) := by
      calc
        _ ≤ R * weightedCount p.geometry A X :=
          mul_le_mul_of_nonneg_right (by dsimp [R]; linarith [le_abs_self B])
            (weightedCount_bounds p.geometry A X).1
        _ ≤ R * (Real.exp 1 * (∑' v, siteWeight p.geometry A v *
            (cellCount p.geometry Finset.univ v X : ℝ))) :=
          mul_le_mul_of_nonneg_left (hw.2.2 j X) hR
        _ = _ := by ring
    have hweight := mul_le_mul_of_nonneg_left hw.2.1
      (show 0 ≤ K * density p by positivity)
    have hE : E * (A.card : ℝ) ≤ max E 0 * density p * (A.card : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hcard
      have hm := le_max_left E 0
      have hz := le_max_right E 0
      nlinarith
    have hz : 0 ≤ density p * (A.card : ℝ) := by positivity
    dsimp [C]
    nlinarith
  have hc := integrable_weightedCount σ hσ A
  have hpairs := integrable_weightedPairs σ hσ A
  have hi := integral_mono (hc.sub (integrable_const _))
    (((hpairs.const_mul _).sub (hc.const_mul _)).sub (integrable_const _)) hpoint
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hc (integrable_const _),
    integral_sub (f := fun X => a/density p*weightedPairs p.geometry A X -
      B*weightedCount p.geometry A X)
      ((hpairs.const_mul _).sub (hc.const_mul _)) (integrable_const _),
    integral_sub (hpairs.const_mul _) (hc.const_mul _)] at hi
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  have hmul := mul_le_mul_of_nonneg_left hi hp.2.2.1.le
  unfold expect
  rw [radius]
  simp only [div_eq_mul_inv] at hmul ⊢
  nlinarith only [hmul]

end SFLean.Full.W.AFD41

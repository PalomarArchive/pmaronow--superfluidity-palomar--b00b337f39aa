module

public import SFLean.Full.Normal.GeometryNodes
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX009
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_mass (L : Length) :
    circleLaw L univ = ENNReal.ofReal L.val := by
  rw [circleLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp [realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]

theorem TorusVolumeStatement_holds : SFLean.Full.Normal.TorusVolumeStatement := by
  intro L
  have : IsFiniteMeasure (circleLaw L) :=
    ⟨by rw [circleLaw_mass]; exact ENNReal.ofReal_lt_top⟩
  simp [singleLaw, Measure.pi_univ, circleLaw_mass, ← ENNReal.ofReal_pow L.property.le]

theorem cutoff_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 ≤ cutoff a r := by
  exact le_min (by norm_num) (div_nonneg (le_max_left _ _) ha.le)

theorem cutoff_le_one (a r : ℝ) : cutoff a r ≤ 1 := min_le_left _ _

theorem cutoff_eq_zero {a r : ℝ} (h : r ≤ 2 * a) : cutoff a r = 0 := by
  simp [cutoff, max_eq_left (sub_nonpos.mpr h)]

theorem cutoff_eq_one {a r : ℝ} (ha : 0 < a) (hr : 3 * a ≤ r) :
    cutoff a r = 1 := by
  apply min_eq_left
  apply (le_div_iff₀ ha).mpr
  linarith [le_max_right 0 (r - 2 * a)]

theorem nearest_nonneg {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    (X : Configuration n L) (y : Torus L) : 0 ≤ nearestCutoff n L a X y := by
  classical
  unfold nearestCutoff
  split_ifs with hn
  · norm_num
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    exact le_csInf (range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact cutoff_nonneg ha _)

theorem nearest_le_one {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    (X : Configuration n L) (y : Torus L) : nearestCutoff n L a X y ≤ 1 := by
  classical
  unfold nearestCutoff
  split_ifs with hn
  · exact le_rfl
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact (csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact cutoff_nonneg ha _⟩
      (mem_range_self i)).trans (cutoff_le_one _ _)

theorem nearest_eq_zero {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    (X : Configuration n L) (y : Torus L)
    (h : ∃ i, torusDistance L y (X i) ≤ 2 * a) : nearestCutoff n L a X y = 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  apply le_antisymm _ (nearest_nonneg ha X y)
  rw [nearestCutoff, ite_eq_right hn]
  have hb : BddBelow (range (fun j => cutoff a (torusDistance L y (X j)))) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact cutoff_nonneg ha _⟩
  simpa only [cutoff_eq_zero hi] using csInf_le hb (mem_range_self i)

theorem nearest_permute {n : ℕ} {L : Length} (a : ℝ) (σ : Equiv.Perm (Fin n))
    (X : Configuration n L) (y : Torus L) :
    nearestCutoff n L a (fun i => X (σ i)) y = nearestCutoff n L a X y := by
  classical
  unfold nearestCutoff
  congr 1
  congr 1
  exact σ.surjective.range_comp (fun i => cutoff a (torusDistance L y (X i)))

theorem OrbitalClearanceStatement_holds : SFLean.Full.Normal.OrbitalClearanceStatement := by
  intro n L a ha _
  constructor
  · intro X y h
    simp [orbital, rawOrbital, nearest_eq_zero ha X y h]
  · intro σ X y
    have hr : rawOrbital n L a (fun i => X (σ i)) = rawOrbital n L a X := by
      funext z
      simp only [rawOrbital, nearest_permute]
    simp only [orbital, orbitalMass, hr]

theorem nearest_measurable (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) :
    Measurable (nearestCutoff n L a X) := by
  classical
  unfold nearestCutoff
  split_ifs
  · exact measurable_const
  · change Measurable (fun y => ⨅ i : Fin n, cutoff a (torusDistance L y (X i)))
    apply Measurable.iInf
    intro i
    apply Continuous.measurable
    unfold cutoff torusDistance
    fun_prop

theorem nearest_eq_one {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    (X : Configuration n L) (y : Torus L)
    (hy : ∀ i, 3 * a ≤ torusDistance L y (X i)) : nearestCutoff n L a X y = 1 := by
  classical
  apply le_antisymm (nearest_le_one ha X y)
  unfold nearestCutoff
  split_ifs with hn
  · exact le_rfl
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    apply le_csInf (range_nonempty _)
    rintro _ ⟨i, rfl⟩
    simpa only [cutoff_eq_one ha (hy i)] using (le_refl (1 : ℝ))

theorem raw_sq_bounds {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    (X : Configuration n L) (y : Torus L) :
    0 ≤ rawOrbital n L a X y ^ 2 ∧ rawOrbital n L a X y ^ 2 ≤ (L.val ^ 3)⁻¹ := by
  have hV : 0 < L.val ^ 3 := pow_pos L.property _
  have hn := nearest_nonneg ha X y
  have hu := nearest_le_one ha X y
  constructor
  · exact sq_nonneg _
  · rw [rawOrbital, mul_pow, inv_pow, Real.sq_sqrt hV.le]
    apply mul_le_of_le_one_right (inv_nonneg.mpr hV.le)
    nlinarith

theorem raw_sq_measurable (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) :
    Measurable (fun y => rawOrbital n L a X y ^ 2) := by
  exact (measurable_const.mul (nearest_measurable n L a X)).pow_const 2

theorem OrbitalMassAssemblyStatement_holds : SFLean.Full.Normal.OrbitalMassAssemblyStatement := by
  intro hvolume hball n L a ha _ X
  classical
  let μ := singleLaw L
  let V := L.val ^ 3
  have hV : 0 < V := pow_pos L.property _
  have hμ : μ univ = ENNReal.ofReal V := hvolume L
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hμreal : μ.real univ = V := by
    rw [Measure.real, hμ, ENNReal.toReal_ofReal hV.le]
  have hmeas := raw_sq_measurable n L a X
  have hint : Integrable (fun y => rawOrbital n L a X y ^ 2) μ := by
    apply (integrable_const V⁻¹).mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (raw_sq_bounds ha X y).2
  refine ⟨hint, ?_, ?_⟩
  · let B : Set (Torus L) := ⋃ i : Fin n, {y | torusDistance L y (X i) < 3 * a}
    have hB : MeasurableSet B := by
      apply MeasurableSet.iUnion
      intro i
      apply IsOpen.measurableSet
      apply isOpen_lt _ continuous_const
      unfold torusDistance
      fun_prop
    have hBbound : μ B ≤ ENNReal.ofReal ((n : ℝ) * (36 * Real.pi * a ^ 3)) := by
      calc
        μ B ≤ ∑ i : Fin n, μ {y | torusDistance L y (X i) < 3 * a} :=
          measure_iUnion_fintype_le μ _
        _ ≤ ∑ _i : Fin n, ENNReal.ofReal (36 * Real.pi * a ^ 3) :=
          Finset.sum_le_sum (fun i _ => hball L a ha (X i))
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    have hBreal : μ.real B ≤ (n : ℝ) * (36 * Real.pi * a ^ 3) := by
      have hnonneg : 0 ≤ (n : ℝ) * (36 * Real.pi * a ^ 3) := by positivity
      change (μ B).toReal ≤ _
      simpa only [ENNReal.toReal_ofReal hnonneg] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hBbound
    have hgood (y : Torus L) (hy : y ∈ Bᶜ) : rawOrbital n L a X y ^ 2 = V⁻¹ := by
      have hd : ∀ i, 3 * a ≤ torusDistance L y (X i) := by
        intro i
        by_contra hi
        exact hy (mem_iUnion.mpr ⟨i, lt_of_not_ge hi⟩)
      rw [rawOrbital, nearest_eq_one ha X y hd, mul_one, inv_pow, Real.sq_sqrt hV.le]
    have hcompare : (∫ y, Bᶜ.indicator (fun _ => V⁻¹) y ∂μ) ≤ orbitalMass n L a X := by
      apply integral_mono ((integrable_const V⁻¹).indicator hB.compl) hint
      intro y
      by_cases hy : y ∈ Bᶜ
      · simpa only [indicator_of_mem hy] using (hgood y hy).ge
      · rw [indicator_of_notMem hy]
        exact sq_nonneg _
    rw [integral_indicator_const _ hB.compl, smul_eq_mul,
      measureReal_compl hB, hμreal] at hcompare
    have hdef : exclusion n L a = ((n : ℝ) * (36 * Real.pi * a ^ 3)) / V := by
      dsimp [exclusion, V]
      ring
    rw [hdef]
    have hmul := mul_le_mul_of_nonneg_right hBreal (inv_nonneg.mpr hV.le)
    have hcancel : V * V⁻¹ = 1 := mul_inv_cancel₀ hV.ne'
    rw [sub_mul, hcancel] at hcompare
    rw [div_eq_mul_inv]
    exact (sub_le_sub_left hmul 1).trans hcompare
  · have hu := integral_mono hint (integrable_const V⁻¹)
      (fun y => (raw_sq_bounds ha X y).2)
    rw [integral_const, smul_eq_mul, hμreal, mul_inv_cancel₀ hV.ne'] at hu
    exact hu

end SFLean.Full.W.NIX009

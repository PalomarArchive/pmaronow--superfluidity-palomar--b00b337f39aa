module

public import SFLean.W.NIX039.Fibers

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

theorem compact_mul_lipschitz {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    {f g : α → ℂ} {K C : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith C g) :
    ∃ B : ℝ≥0, LipschitzWith B (fun x => f x * g x) := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hA' x : ‖f x‖ ≤ (Real.toNNReal A : ℝ) := (hA x (mem_univ _)).trans (Real.le_coe_toNNReal A)
  have hB' x : ‖g x‖ ≤ (Real.toNNReal B : ℝ) := (hB x (mem_univ _)).trans (Real.le_coe_toNNReal B)
  refine ⟨Real.toNNReal A * C + Real.toNNReal B * K, LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  rw [dist_eq_norm]
  calc
    _ = ‖f X * (g X - g Y) + (f X - f Y) * g Y‖ := by congr 1; ring
    _ ≤ ‖f X‖ * ‖g X - g Y‖ + ‖f X - f Y‖ * ‖g Y‖ := by
      simpa only [norm_mul] using norm_add_le (f X * (g X - g Y)) ((f X - f Y) * g Y)
    _ ≤ (Real.toNNReal A : ℝ) * ((C : ℝ) * dist X Y) +
        ((K : ℝ) * dist X Y) * (Real.toNNReal B : ℝ) := by
      gcongr
      · exact hA' _
      · simpa only [dist_eq_norm] using hg.dist_le_mul X Y
      · simpa only [dist_eq_norm] using hf.dist_le_mul X Y
      · exact hB' _
    _ = _ := by push_cast; ring

theorem insert_dist_le {n : ℕ} {L : Length}
    (X Y : Configuration n L) (y : Torus L) : dist (insert X y) (insert Y y) ≤ dist X Y := by
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [SFLean.Full.Normal.insert, Fin.cons_zero, dist_self] using
      (dist_nonneg : 0 ≤ dist X Y)
  · simpa only [SFLean.Full.Normal.insert, Fin.cons_succ] using dist_le_pi_dist X Y j

theorem fiber_integral_lipschitz {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ C : ℝ≥0, LipschitzWith C (fun X => ∫ y, f (insert X y) ∂singleLaw L) := by
  letI := singleLaw_finite L
  have hi (X : Configuration n L) : Integrable (fun y => f (insert X y)) (singleLaw L) :=
    (hf.continuous.comp (continuous_id.finCons continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨(K : ℝ) * (singleLaw L).real univ,
    mul_nonneg K.coe_nonneg measureReal_nonneg⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  rw [dist_eq_norm, ← integral_sub (hi X) (hi Y)]
  calc
    _ ≤ ((K : ℝ) * dist X Y) * (singleLaw L).real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => by
        simpa only [dist_eq_norm] using
          (hf.dist_le_mul (insert X y) (insert Y y)).trans
            (mul_le_mul_of_nonneg_left (insert_dist_le X Y y) K.coe_nonneg))
    _ = _ := by
      change (K : ℝ) * dist X Y * (singleLaw L).real univ =
        ((K : ℝ) * (singleLaw L).real univ) * dist X Y
      ring

theorem orbitalFunction_insert (n : ℕ) (L : Length) (a : ℝ)
    (X : Configuration n L) (y : Torus L) :
    orbitalFunction n L a (insert X y) = (orbital n L a X y : ℂ) := by rfl

theorem rawFunction_insert (n : ℕ) (L : Length) (a : ℝ)
    (X : Configuration n L) (y : Torus L) :
    rawFunction n L a (insert X y) = (rawOrbital n L a X y : ℂ) := by rfl

theorem orbitalMass_lipschitz (hr : RawOrbitalWeakStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ≥0, LipschitzWith K (orbitalMass n L a) := by
  obtain ⟨K, hK⟩ := (hr n L a ha).2
  obtain ⟨C, hC⟩ := compact_mul_lipschitz hK hK
  obtain ⟨B, hB⟩ := fiber_integral_lipschitz hC
  have he : (fun X => ∫ y, rawFunction n L a (insert X y) * rawFunction n L a (insert X y)
      ∂singleLaw L) = (fun X => (orbitalMass n L a X : ℂ)) := by
    funext X
    simp only [rawFunction_insert]
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    simp only [orbitalMass, pow_two]
  rw [he] at hB
  refine ⟨B, LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  simpa only [Complex.isometry_ofReal.dist_eq] using hB.dist_le_mul X Y

theorem massRoot_lipschitz (hm : OrbitalMassStatement) (hr : RawOrbitalWeakStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (he : exclusion n L a < 1) :
    ∃ K : ℝ≥0, LipschitzWith K (fun X => (Real.sqrt (orbitalMass n L a X) : ℂ)) := by
  obtain ⟨K, hK⟩ := orbitalMass_lipschitz hr n L a ha
  let s := Real.sqrt (1 - exclusion n L a)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.2 he)
  have hmpos X : 0 < orbitalMass n L a X := (sub_pos.2 he).trans_le (hm n L a ha he X).2.1
  have hsle X : s ≤ Real.sqrt (orbitalMass n L a X) := Real.sqrt_le_sqrt (hm n L a ha he X).2.1
  refine ⟨⟨(K : ℝ) / s, div_nonneg K.coe_nonneg hs.le⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  change dist (Real.sqrt (orbitalMass n L a X) : ℂ) (Real.sqrt (orbitalMass n L a Y) : ℂ) ≤
    ((K : ℝ) / s) * dist X Y
  rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
  have hid : |Real.sqrt (orbitalMass n L a X) - Real.sqrt (orbitalMass n L a Y)| *
      (Real.sqrt (orbitalMass n L a X) + Real.sqrt (orbitalMass n L a Y)) =
        |orbitalMass n L a X - orbitalMass n L a Y| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (hmpos X).le, Real.sq_sqrt (hmpos Y).le]
  have hb : |Real.sqrt (orbitalMass n L a X) - Real.sqrt (orbitalMass n L a Y)| * s ≤
      (K : ℝ) * dist X Y := by
    calc
      _ ≤ |Real.sqrt (orbitalMass n L a X) - Real.sqrt (orbitalMass n L a Y)| *
          (Real.sqrt (orbitalMass n L a X) + Real.sqrt (orbitalMass n L a Y)) := by
        gcongr
        exact (hsle X).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      _ = _ := hid
      _ ≤ _ := by simpa only [Real.dist_eq] using hK.dist_le_mul X Y
  have hb' := (le_div_iff₀ hs).2 hb
  simpa only [div_mul_eq_mul_div] using hb'

end SFLean.Full.W.NIX039

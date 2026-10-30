module

public import SFLean.W.DEDUP05.TorusRegularity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem pointLaw_finite (L : OAI.HardSphere.Length) : IsFiniteMeasure (pointLaw (.torus L)) := by
  have : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  have : IsFiniteMeasure (realLaw.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  change IsFiniteMeasure (Measure.pi (fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val)))
  infer_instance

theorem mass_lipschitz (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fiberMass (j := n) (.torus L) r w) := by
  obtain ⟨K, hK⟩ := raw_lipschitz L r w hw n
  let A : ℝ≥0 := ⟨w.bound+1, by linarith [hw.2.2.2.2.1]⟩
  have hb (Y : Config (n+1)) :
      |rawOrbital (.torus L) r w (Fin.tail Y) (Y 0)| ≤ A := by
    rw [THW036.rawOrbital_eq_mul_minimumCutoff, abs_mul,
      abs_of_nonneg (THW036.minimumCutoff_nonneg _ _ _ _)]
    exact (mul_le_mul_of_nonneg_left (THW036.minimumCutoff_le_one _ _ _ _) (abs_nonneg _)).trans
      (by rw [mul_one]; exact orbital_abs_bound _ _ hw _)
  have hsq := bounded_mul_lipschitz hK hK A A hb hb
  let := pointLaw_finite L
  let M : ℝ≥0 := ⟨(pointLaw (.torus L)).real univ, measureReal_nonneg⟩
  refine ⟨(K*A+A*K)*M, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  rw [Real.dist_eq, fiberMass, fiberMass, ← integral_sub
    (THW036.rawOrbital_sq_integrable _ r w hw X)
    (THW036.rawOrbital_sq_integrable _ r w hw Y)]
  have hi (y : Point) : dist (Fin.cons y X : Config (n+1)) (Fin.cons y Y : Config (n+1)) ≤ dist X Y := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact dist_le_pi_dist X Y i
  have hbound : ∀ᵐ y ∂pointLaw (.torus L),
      ‖rawOrbital (.torus L) r w X y^2 - rawOrbital (.torus L) r w Y y^2‖ ≤
        ((K*A+A*K : ℝ≥0) : ℝ)*dist X Y := by
    apply Eventually.of_forall
    intro y
    have h := (hsq.dist_le_mul (Fin.cons y X) (Fin.cons y Y)).trans
      (mul_le_mul_of_nonneg_left (hi y) (NNReal.coe_nonneg _))
    simpa only [Fin.tail_cons, Fin.cons_zero, pow_two, Real.dist_eq, Real.norm_eq_abs] using h
  have h := norm_integral_le_of_norm_le_const hbound
  change _ ≤ ((K*A+A*K : ℝ≥0) : ℝ) * (pointLaw (.torus L)).real univ * dist X Y
  simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

theorem safe_normalization_lipschitz {α : Type*} [PseudoMetricSpace α]
    {f m : α → ℝ} {K C : ℝ≥0} (hf : LipschitzWith K f) (hm : LipschitzWith C m)
    (A : ℝ≥0) (hb : ∀ x, |f x| ≤ A) (hhi : ∀ x, m x ≤ 1) :
    ∃ D : ℝ≥0, LipschitzWith D (fun x => f x / max (Real.sqrt (m x)) (1/2)) := by
  let S : Set (ℝ × ℝ) := Icc (-(A : ℝ)) A ×ˢ Icc (1/4) 1
  have hs : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 / Real.sqrt p.2) S := by
    intro p hp
    have hp0 : 0 < p.2 := lt_of_lt_of_le (by norm_num) hp.2.1
    exact contDiffWithinAt_fst.div (contDiffWithinAt_snd.sqrt hp0.ne')
      (Real.sqrt_pos.mpr hp0).ne'
  obtain ⟨D,hD⟩ := hs.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have he (t : ℝ) : Real.sqrt (max t (1/4)) = max (Real.sqrt t) (1/2) := by
    have hq : Real.sqrt (1/4 : ℝ) = 1/2 := by norm_num
    by_cases ht : (1/4 : ℝ) ≤ t
    · have h : (1/2 : ℝ) ≤ Real.sqrt t := hq ▸ Real.sqrt_le_sqrt ht
      rw [max_eq_left ht, max_eq_left h]
    · have ht' := le_of_not_ge ht
      have h : Real.sqrt t ≤ (1/2 : ℝ) := hq ▸ Real.sqrt_le_sqrt ht'
      rw [max_eq_right ht', max_eq_right h, hq]
  refine ⟨D*max K C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hmem (x : α) : (f x, max (m x) (1/4)) ∈ S :=
    ⟨abs_le.mp (hb x), le_max_right _ _, max_le (hhi x) (by norm_num)⟩
  have h := (hD.dist_le_mul _ (hmem x) _ (hmem y)).trans
    (mul_le_mul_of_nonneg_left ((hf.prodMk (hm.max_const (1/4))).dist_le_mul x y)
      D.coe_nonneg)
  simpa only [he, NNReal.coe_mul, mul_assoc] using h

theorem normalized_lipschitz (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (n+1) =>
      normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0)) := by
  obtain ⟨K,hK⟩ := raw_lipschitz L r w hw n
  obtain ⟨C,hC⟩ := mass_lipschitz L r w hw n
  have ht : LipschitzWith 1 (Fin.tail : Config (n+1) → Config n) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    exact dist_le_pi_dist X Y i.succ
  have hm : LipschitzWith C (fun Y : Config (n+1) => fiberMass (.torus L) r w (Fin.tail Y)) :=
    by simpa only [mul_one, Function.comp_def] using hC.comp ht
  let A : ℝ≥0 := ⟨w.bound+1, by linarith [hw.2.2.2.2.1]⟩
  apply safe_normalization_lipschitz hK hm A
  · intro Y
    rw [THW036.rawOrbital_eq_mul_minimumCutoff, abs_mul,
      abs_of_nonneg (THW036.minimumCutoff_nonneg _ _ _ _)]
    exact (mul_le_mul_of_nonneg_left (THW036.minimumCutoff_le_one _ _ _ _) (abs_nonneg _)).trans
      (by rw [mul_one]; exact orbital_abs_bound _ _ hw _)
  · intro Y
    exact THW036.fiberMass_le_one _ r w hw _

end SFLean.Full.W.DEDUP05

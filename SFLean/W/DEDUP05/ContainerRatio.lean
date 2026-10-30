module

public import SFLean.W.DEDUP05.TorusNormalization
public import SFLean.W.THW036.Support

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem container_distance_eq_dist (U : Set Point) (x y : Point) :
    distance (.container U) x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [PiLp.dist_eq_of_L2]
  simp only [distance, Real.dist_eq, sq_abs]

theorem container_distance_lipschitz (U : Set Point) (n : ℕ) (i : Fin n) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (n+1) =>
      distance (.container U) (Y 0) (Y i.succ)) := by
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (j : Fin (n+1)) : LipschitzWith E (fun Y : Config (n+1) =>
      WithLp.toLp 2 (Y j)) := by
    have hj : LipschitzWith 1 (fun Y : Config (n+1) => Y j) := LipschitzWith.eval j
    simpa only [mul_one, E, Function.comp_def] using
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => ℝ)).comp hj
  refine ⟨2 * max E E, ?_⟩
  convert LipschitzWith.dist.comp ((he 0).prodMk (he i.succ)) using 1
  ext Y
  exact container_distance_eq_dist U _ _

theorem minimum_container_lipschitz (U : Set Point) (r : ℝ) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (n+1) =>
      THW036.minimumCutoff (.container U) r (Fin.tail Y) (Y 0)) := by
  obtain ⟨Kh, hKh⟩ := cutoff_lipschitz r
  choose Kd hKd using container_distance_lipschitz U n
  let f : Option (Fin n) → Config (n+1) → ℝ := fun i Y =>
    i.elim 1 (fun k => insertionCutoff r (distance (.container U) (Y 0) (Y k.succ)))
  let K : Option (Fin n) → ℝ≥0 := fun i => i.elim 0 (fun k => Kh*Kd k)
  have hf (i) : LipschitzWith (K i) (f i) := by
    cases i with
    | none => exact LipschitzWith.const _
    | some i => exact hKh.comp (hKd i)
  have hmin := NIX034.finite_minimum_lipschitz f K hf
  have hset (Y : Config (n+1)) : Set.range (fun i => f i Y) =
      insert 1 (Set.range (fun i : Fin n =>
        insertionCutoff r (distance (.container U) (Y 0) (Y i.succ)))) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i <;> simp [f]
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩
  simp_rw [hset] at hmin
  exact ⟨∑ i, K i, hmin⟩

theorem container_mass_lipschitz (U : Set Point) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.container U) w) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fiberMass (j := n) (.container U) r w) := by
  obtain ⟨K, hK⟩ := minimum_container_lipschitz U r n
  have hb (Y : Config (n+1)) :
      |THW036.minimumCutoff (.container U) r (Fin.tail Y) (Y 0)| ≤ (1 : ℝ≥0) := by
    rw [abs_of_nonneg (THW036.minimumCutoff_nonneg _ _ _ _)]
    exact THW036.minimumCutoff_le_one _ _ _ _
  have hsq := bounded_mul_lipschitz hK hK 1 1 hb hb
  refine ⟨K*1+1*K, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  rw [Real.dist_eq, fiberMass, fiberMass, ← integral_sub
    (THW036.rawOrbital_sq_integrable _ r w hw X)
    (THW036.rawOrbital_sq_integrable _ r w hw Y)]
  have hi (y : Point) : dist (Fin.cons y X : Config (n+1)) (Fin.cons y Y : Config (n+1)) ≤ dist X Y := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact dist_le_pi_dist X Y i
  have hbound : ∀ᵐ y ∂pointLaw (.container U),
      ‖rawOrbital (.container U) r w X y^2 - rawOrbital (.container U) r w Y y^2‖ ≤
        w.value y^2 * (((K*1+1*K : ℝ≥0) : ℝ)*dist X Y) := by
    apply Eventually.of_forall
    intro y
    have h := (hsq.dist_le_mul (Fin.cons y X) (Fin.cons y Y)).trans
      (mul_le_mul_of_nonneg_left (hi y) (NNReal.coe_nonneg _))
    simp only [Fin.tail_cons, Fin.cons_zero] at h
    rw [THW036.rawOrbital_eq_mul_minimumCutoff, THW036.rawOrbital_eq_mul_minimumCutoff,
      mul_pow, mul_pow, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [pow_two, Real.dist_eq, Real.norm_eq_abs] using h
  have h := norm_integral_le_of_norm_le (hw.2.2.1.mul_const _) hbound
  simpa only [Real.norm_eq_abs, integral_mul_const, hw.2.2.2.1, one_mul] using h

def containerRatio {n : ℕ} (U : Set Point) (r : ℝ) (w : Orbital) (Y : Config (n+1)) : ℝ :=
  THW036.minimumCutoff (.container U) r (Fin.tail Y) (Y 0) /
    max (Real.sqrt (fiberMass (.container U) r w (Fin.tail Y))) (1/2)

theorem containerRatio_lipschitz (U : Set Point) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.container U) w) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (containerRatio (n := n) U r w) := by
  obtain ⟨K,hK⟩ := minimum_container_lipschitz U r n
  obtain ⟨C,hC⟩ := container_mass_lipschitz U r w hw n
  have ht : LipschitzWith 1 (Fin.tail : Config (n+1) → Config n) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    exact dist_le_pi_dist X Y i.succ
  have hm : LipschitzWith C (fun Y : Config (n+1) => fiberMass (.container U) r w (Fin.tail Y)) :=
    by simpa only [mul_one, Function.comp_def] using hC.comp ht
  apply safe_normalization_lipschitz hK hm 1
  · intro Y
    rw [abs_of_nonneg (THW036.minimumCutoff_nonneg _ _ _ _)]
    exact THW036.minimumCutoff_le_one _ _ _ _
  · intro Y
    exact THW036.fiberMass_le_one _ r w hw _

theorem containerRatio_bound {n : ℕ} (U : Set Point) (r : ℝ) (w : Orbital)
    (Y : Config (n+1)) : |containerRatio U r w Y| ≤ 2 := by
  have hd := THW036.normalizedOrbital_denominator_pos (.container U) r w (Fin.tail Y)
  have hn := THW036.minimumCutoff_nonneg (.container U) r (Fin.tail Y) (Y 0)
  rw [containerRatio, abs_of_nonneg (div_nonneg hn hd.le), div_le_iff₀ hd]
  have hb := THW036.minimumCutoff_le_one (.container U) r (Fin.tail Y) (Y 0)
  have he := le_max_right (Real.sqrt (fiberMass (.container U) r w (Fin.tail Y))) (1/2 : ℝ)
  linarith

theorem normalized_container_factor {n : ℕ} (U : Set Point) (r : ℝ) (w : Orbital)
    (Y : Config (n+1)) :
    normalizedOrbital (.container U) r w (Fin.tail Y) (Y 0) =
      w.value (Y 0) * containerRatio U r w Y := by
  rw [normalizedOrbital, THW036.rawOrbital_eq_mul_minimumCutoff, containerRatio, mul_div_assoc]

end SFLean.Full.W.DEDUP05

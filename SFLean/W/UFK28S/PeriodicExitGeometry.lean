module

public import SFLean.W.UFK28S.PeriodicLaplacian
public import SFLean.W.LNX013.Confinement
public import SFLean.W.HFKA.BridgeWeights

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace SFLean.Full.W.UFK28S

open Operators Contrib.BHYP Defs.Paths

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

omit [DecidableEq ι] in
theorem bridgePoint_endpoint_dist (κ : ι → ℝ) (t : Duration)
    (x y : Euclidean ι) (noise : ι → Noise) (δ : ℝ) (hδ : 0 ≤ δ)
    (hxy : ∀ i, |x i - y i| ≤ δ / 2)
    (hn : ∀ i, Real.sqrt (2 * κ i * t.val) * ‖bridge (noise i)‖ ≤ δ / 2)
    (s : Time) :
    dist (periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i))
      (periodicProject ι L (fun i => y i)) ≤ δ := by
  apply (dist_pi_le_iff hδ).mpr
  intro i
  change dist ((bridgePoint ι κ t x y noise s i : ℝ) : AddCircle L.val)
    ((y i : ℝ) : AddCircle L.val) ≤ δ
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  change |x i + s.val * (y i - x i) +
    Real.sqrt (2 * κ i * t.val) * bridge (noise i) s - y i| ≤ δ
  have he : x i + s.val * (y i - x i) +
      Real.sqrt (2 * κ i * t.val) * bridge (noise i) s - y i =
      (1 - s.val) * (x i - y i) +
        Real.sqrt (2 * κ i * t.val) * bridge (noise i) s := by ring
  rw [he]
  calc
    _ ≤ |(1 - s.val) * (x i - y i)| +
        |Real.sqrt (2 * κ i * t.val) * bridge (noise i) s| := abs_add_le _ _
    _ ≤ δ / 2 + δ / 2 := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr s.property.2)]
        exact (mul_le_mul_of_nonneg_left (hxy i)
          (sub_nonneg.mpr s.property.2)).trans
            (by nlinarith [s.property.1])
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left ((bridge (noise i)).norm_coe_le_norm s)
          (Real.sqrt_nonneg _)).trans (hn i)
    _ = δ := by ring

theorem bridge_survives_of_bounds (κ : ι → ℝ) (t : Duration)
    (G K : Set (Periodic ι L)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hKG : Metric.cthickening δ K ⊆ G)
    (x y : Euclidean ι) (hy : periodicProject ι L (fun i => y i) ∈ K)
    (noise : ι → Noise) (hxy : ∀ i, |x i - y i| ≤ δ / 2)
    (hn : ∀ i, Real.sqrt (2 * κ i * t.val) * ‖bridge (noise i)‖ ≤ δ / 2) :
    ∀ s : Time, periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i) ∈ G := by
  intro s
  apply hKG
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ hy
    (bridgePoint_endpoint_dist ι L κ t x y noise δ hδ hxy hn s)

omit [DecidableEq ι] in
theorem bridgeNoise_tail :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ R : ℝ, 0 ≤ R →
      bridgeNoiseLaw ι {noise | ∃ i, R ≤ ‖bridge (noise i)‖} ≤
        (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (M * Real.exp (-c * R^2)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  obtain ⟨c, M, hc, hM, ht⟩ := LNX013.scalar_bridge_tail
  refine ⟨c, M, hc, hM, fun R hR => ?_⟩
  have he : {noise : ι → Noise | ∃ i, R ≤ ‖bridge (noise i)‖} =
      ⋃ i, {noise : ι → Noise | R ≤ ‖bridge (noise i)‖} := by ext noise; simp
  rw [he]
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal (M * Real.exp (-c * R^2)) := by
      apply Finset.sum_le_sum
      intro i _
      have hp : MeasurePreserving (fun noise : ι → Noise => bridge (noise i))
          (bridgeNoiseLaw ι) bridgeLaw :=
        (show MeasurePreserving bridge noiseLaw bridgeLaw from
          ⟨measurable_bridge, rfl⟩).comp
            (measurePreserving_eval (fun _ : ι => noiseLaw) i)
      have hE : MeasurableSet {w : C(Time, ℝ) | R ≤ ‖w‖} :=
        measurableSet_le measurable_const measurable_norm
      exact (hp.measure_preimage hE.nullMeasurableSet).le.trans (ht R hR)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem near_bridge_exit_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G K : Set (Periodic ι L)) (δ : ℝ) (hδ : 0 < δ)
    (hKG : Metric.cthickening δ K ⊆ G) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ (t : Duration) (x y : Euclidean ι),
      periodicProject ι L (fun i => y i) ∈ K →
      (∀ i, |x i - y i| ≤ δ / 2) →
      bridgeNoiseLaw ι {noise | ¬∀ s : Time,
        periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i) ∈ G} ≤
          ENNReal.ofReal (M * Real.exp (-c / t.val)) := by
  obtain ⟨c, M, hc, hM, ht⟩ := bridgeNoise_tail ι
  let A : ℝ := 1 + ∑ i, κ i
  have hA : 0 < A := by
    have hsum : 0 ≤ ∑ i, κ i := Finset.sum_nonneg fun i _ => (hκ i).le
    dsimp [A]
    linarith
  have hiA (i : ι) : κ i ≤ A := by
    have hi : κ i ≤ ∑ j, κ j :=
      Finset.single_le_sum (fun j _ => (hκ j).le) (Finset.mem_univ i)
    dsimp [A]
    linarith
  refine ⟨c * δ^2 / (8 * A), ((Fintype.card ι : ℝ) + 1) * M,
    div_pos (mul_pos hc (sq_pos_of_pos hδ)) (by positivity), by positivity, ?_⟩
  intro t x y hy hxy
  let R : ℝ := δ / (2 * Real.sqrt (2 * A * t.val))
  have hroot : 0 < Real.sqrt (2 * A * t.val) :=
    Real.sqrt_pos.mpr (by have := t.property; positivity)
  have hR : 0 < R := div_pos hδ (by positivity)
  have hnoise : ∀ noise : ι → Noise,
      (∀ i, ‖bridge (noise i)‖ ≤ R) →
      ∀ i, Real.sqrt (2 * κ i * t.val) * ‖bridge (noise i)‖ ≤ δ / 2 := by
    intro noise hn i
    have hsqrt : Real.sqrt (2 * κ i * t.val) ≤ Real.sqrt (2 * A * t.val) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hiA i) (by norm_num)) t.property.le
    calc
      _ ≤ Real.sqrt (2 * A * t.val) * R :=
        mul_le_mul hsqrt (hn i) (norm_nonneg _) hroot.le
      _ = δ / 2 := by dsimp [R]; field_simp
  have hsub : {noise : ι → Noise | ¬∀ s : Time,
      periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i) ∈ G} ⊆
      {noise | ∃ i, R ≤ ‖bridge (noise i)‖} := by
    intro noise hbad
    by_contra hn
    have hb : ∀ i, ‖bridge (noise i)‖ ≤ R := by
      intro i
      exact (lt_of_not_ge fun hi => hn ⟨i, hi⟩).le
    exact hbad (bridge_survives_of_bounds ι L κ t G K δ hδ.le hKG x y hy noise
      hxy (hnoise noise hb))
  have hexp : -c * R^2 = -(c * δ^2 / (8 * A)) / t.val := by
    dsimp [R]
    rw [div_pow, mul_pow, Real.sq_sqrt (by have := t.property; positivity)]
    field_simp
    ring
  calc
    _ ≤ bridgeNoiseLaw ι {noise | ∃ i, R ≤ ‖bridge (noise i)‖} := measure_mono hsub
    _ ≤ (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (M * Real.exp (-c * R^2)) :=
      ht R hR.le
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * M *
        Real.exp (-(c * δ^2 / (8 * A)) / t.val)) := by
      rw [hexp, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ))]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.exp_pos (-(c * δ^2 / (8 * A)) / t.val)]

end SFLean.Full.W.UFK28S

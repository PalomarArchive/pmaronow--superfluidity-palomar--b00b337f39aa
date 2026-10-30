module

public import SFLean.W.ARM1801.NormalizedRegularity
public import SFLean.Full.Contrib.RESID2.ContainerDifferential

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID226
open SFLean.Full.Thermal.Energy

theorem container_distance_lipschitz (U : Set Point) (j : ℕ) (i : Fin j) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun Y : Config (j+1) => distance (.container U) (Y 0) (Y i.succ)) := by
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (k : Fin (j+1)) : LipschitzWith E
      (fun Y : Config (j+1) => WithLp.toLp 2 (Y k)) := by
    simpa only [mul_one, E, Function.comp_def] using
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (LipschitzWith.eval (α := fun _ : Fin (j+1) => Point) k)
  refine ⟨2 * max E E, ?_⟩
  convert LipschitzWith.dist.comp ((he 0).prodMk (he i.succ)) using 1
  funext Y
  simp only [Function.comp_apply, Function.uncurry_apply_pair, distance,
    PiLp.dist_eq_of_L2, Real.dist_eq, sq_abs]

theorem minimum_cutoff_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      THW036.minimumCutoff (.container U) r (Fin.tail Y) (Y 0)) := by
  let f : Option (Fin j) → Config (j+1) → ℝ
    | none => fun _ => 1
    | some i => fun Y => insertionCutoff r (distance (.container U) (Y 0) (Y i.succ))
  have hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i) := by
    intro i
    cases i with
    | none => exact ⟨0, LipschitzWith.const 1⟩
    | some i =>
      obtain ⟨C, hC⟩ := ARM1801.insertion_cutoff_lipschitz hr
      obtain ⟨D, hD⟩ := container_distance_lipschitz U j i
      exact ⟨C*D, hC.comp hD⟩
  choose K hK using hf
  have hh := NIX034.finite_minimum_lipschitz f K hK
  have he (Y : Config (j+1)) :
      range (fun i => f i Y) = insert 1
        (range (fun i : Fin j => insertionCutoff r (distance (.container U) (Y 0) (Fin.tail Y i)))) := by
    ext z
    simp [f, Option.exists, eq_comm, Fin.tail]
  refine ⟨∑ i, K i, ?_⟩
  convert hh using 1
  simp only [he]
  rfl

theorem orbital_value_norm_bound {g : Geometry} {w : Orbital}
    (hw : orbitalValid g w) (y : Point) :
    ‖(w.value y : ℂ)‖ ≤ Real.sqrt w.bound := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    hw.2.2.2.2.2.1 y, sq_abs (w.value y)]

theorem raw_norm_bound {g : Geometry} {r : ℝ} {w : Orbital} {j : ℕ}
    (hw : orbitalValid g w) (X : Config j) (y : Point) :
    ‖(rawOrbital g r w X y : ℂ)‖ ≤ Real.sqrt w.bound := by
  have hs : ‖(rawOrbital g r w X y : ℂ)‖^2 ≤ w.bound := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (THW036.rawOrbital_sq_le g r w X y).trans (hw.2.2.2.2.2.1 y)
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    norm_nonneg (rawOrbital g r w X y : ℂ)]

theorem raw_multiplier_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (w : Orbital) (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      (rawOrbital (.container U) r w (Fin.tail Y) (Y 0) : ℂ)) := by
  obtain ⟨C, hC⟩ := hw.1.lipschitzWith_of_hasCompactSupport hw.2.1.1 (by simp)
  have hA : LipschitzWith C (fun Y : Config (j+1) => (w.value (Y 0) : ℂ)) := by
    simpa only [mul_one, Function.comp_def] using
      (Complex.isometry_ofReal.lipschitzWith_iff _).mpr
        (hC.comp (LipschitzWith.eval (α := fun _ : Fin (j+1) => Point) 0))
  obtain ⟨B, hB⟩ := minimum_cutoff_lipschitz hr U j
  have hc := (Complex.isometry_ofReal.lipschitzWith_iff _).mpr hB
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hh := ARM1801.bounded_mul_lipschitz (A := M) (B := 1) hA hc
    (fun Y => orbital_value_norm_bound hw (Y 0)) (fun Y => by
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (THW036.minimumCutoff_nonneg _ _ _ _)]
      exact THW036.minimumCutoff_le_one _ _ _ _)
  refine ⟨M*B+1*C, ?_⟩
  convert! hh using 1
  simp only [rawOrbital, THW036.minimumCutoff, Complex.ofReal_mul, Function.comp_def]

theorem raw_square_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (w : Orbital) (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      rawOrbital (.container U) r w (Fin.tail Y) (Y 0) ^ 2) := by
  obtain ⟨C, hC⟩ := raw_multiplier_lipschitz hr U w hw j
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hh := ARM1801.bounded_mul_lipschitz (A := M) (B := M) hC hC
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0))
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0))
  refine ⟨M*C+M*C, LipschitzWith.of_dist_le_mul fun Y Z => ?_⟩
  simpa only [← pow_two, ← Complex.ofReal_pow, Complex.isometry_ofReal.dist_eq]
    using hh.dist_le_mul Y Z

theorem raw_eq_zero_off_support {j : ℕ} (U : Set Point) (r : ℝ) (w : Orbital)
    (X : Config j) {y : Point} (hy : y ∉ tsupport w.value) :
    rawOrbital (.container U) r w X y = 0 := by
  simp only [rawOrbital, image_eq_zero_of_notMem_tsupport hy, zero_mul]

theorem fiber_mass_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (w : Orbital) (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fiberMass (j := j) (.container U) r w) := by
  have hS : IsCompact (tsupport w.value) := hw.2.1.1
  let : euclideanLaw.IsAddHaarMeasure := by unfold euclideanLaw realLaw; infer_instance
  have : IsFiniteMeasure (euclideanLaw.restrict (tsupport w.value)) :=
    ⟨by simpa using hS.measure_lt_top (μ := euclideanLaw)⟩
  obtain ⟨C, hC⟩ := raw_square_lipschitz hr U w hw j
  let M : ℝ≥0 := ⟨(euclideanLaw.restrict (tsupport w.value)).real univ, measureReal_nonneg⟩
  have he (X : Config j) : fiberMass (.container U) r w X =
      ∫ y, rawOrbital (.container U) r w X y ^ 2 ∂euclideanLaw.restrict (tsupport w.value) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [raw_eq_zero_off_support U r w X hy, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨C*M, LipschitzWith.of_dist_le_mul fun X Z => ?_⟩
  have hi (X : Config j) : Integrable
      (fun y => rawOrbital (.container U) r w X y ^ 2) euclideanLaw :=
    THW036.rawOrbital_sq_integrable (.container U) r w hw X
  rw [Real.dist_eq, he, he, ← integral_sub (hi X).restrict (hi Z).restrict]
  have hb : ∀ᵐ y ∂euclideanLaw.restrict (tsupport w.value),
      ‖rawOrbital (.container U) r w X y ^ 2 - rawOrbital (.container U) r w Z y ^ 2‖ ≤
        (C : ℝ) * dist X Z := by
    apply Eventually.of_forall
    intro y
    have h := hC.dist_le_mul (Fin.cons y X) (Fin.cons y Z)
    simp only [Fin.tail_cons, Fin.cons_zero, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ARM1801.cons_dist_le X Z y) C.coe_nonneg)
  have h := norm_integral_le_of_norm_le_const hb
  change _ ≤ (C : ℝ) * (euclideanLaw.restrict (tsupport w.value)).real univ * dist X Z
  simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

theorem normalized_multiplier_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (w : Orbital) (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (SFLean.Full.Contrib.DEDUP06.multiplier
      (j := j) (.container U) r w) := by
  obtain ⟨K, hK⟩ := raw_multiplier_lipschitz hr U w hw j
  obtain ⟨C, hC⟩ := fiber_mass_lipschitz hr U w hw j
  let m : Config (j+1) → ℝ := fun Y => max (fiberMass (.container U) r w (Fin.tail Y)) (1/4)
  have hm : LipschitzWith C m := by
    simpa only [mul_one, m, Function.comp_def] using
      (hC.comp (ARM1801.tail_lipschitz j)).max_const (1/4)
  obtain ⟨D, hD⟩ := ARM1801.bounded_normalized_lipschitz hK hm
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0)) (by norm_num : (0 : ℝ) < 1/4)
    (fun _ => le_max_right _ _) (fun Y => max_le
      (THW036.fiberMass_le_one (.container U) r w hw (Fin.tail Y)) (by norm_num))
  refine ⟨D, ?_⟩
  convert hD using 1
  funext Y
  simp only [SFLean.Full.Contrib.DEDUP06.multiplier, normalizedOrbital, Complex.ofReal_div, m,
    ARM1801.sqrt_clipped_mass _ (THW036.fiberMass_nonneg (.container U) r w (Fin.tail Y))]

end SFLean.Full.W.RESID226

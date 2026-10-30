module

public import SFLean.W.RESID227.Support

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID227
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM1801

theorem insertion_distance_lipschitz (U : Set Point) (j : ℕ) (i : Fin j) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun Y : Config (j+1) => distance (.container U) (Y 0) (Y i.succ)) := by
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (k : Fin (j+1)) : LipschitzWith E
      (fun Y : Config (j+1) => WithLp.toLp 2 (Y k)) := by
    have hk : LipschitzWith 1 (fun Y : Config (j+1) => Y k) := LipschitzWith.eval k
    simpa only [mul_one, E, Function.comp_def] using
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => ℝ)).comp hk
  have hd := LipschitzWith.dist.comp ((he 0).prodMk (he i.succ))
  refine ⟨2 * max E E, ?_⟩
  convert! hd using 1
  ext Y
  simp [distance, PiLp.dist_eq_of_L2, Real.dist_eq, sq_abs]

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
      obtain ⟨C, hC⟩ := insertion_cutoff_lipschitz hr
      obtain ⟨D, hD⟩ := insertion_distance_lipschitz U j i
      exact ⟨C*D, hC.comp hD⟩
  choose K hK using hf
  have hh := NIX034.finite_minimum_lipschitz f K hK
  have he (Y : Config (j+1)) :
      range (fun i => f i Y) = insert 1
        (range (fun i : Fin j => insertionCutoff r
          (distance (.container U) (Y 0) (Fin.tail Y i)))) := by
    ext z
    simp [f, Option.exists, eq_comm, Fin.tail]
  refine ⟨∑ i, K i, ?_⟩
  convert! hh using 1
  simp only [he]
  rfl

theorem orbital_head_lipschitz (U : Set Point) (w : Orbital)
    (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) => (w.value (Y 0) : ℂ)) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hw.2.1.1 hw.1 (by simp)
  have he : LipschitzWith 1 (fun Y : Config (j+1) => Y 0) := LipschitzWith.eval 0
  have hc : LipschitzWith K (fun Y : Config (j+1) => w.value (Y 0)) := by
    simpa only [mul_one, Function.comp_def] using hK.comp he
  exact ⟨K, (Complex.isometry_ofReal.lipschitzWith_iff K).mpr hc⟩

theorem orbital_value_norm_bound {U : Set Point} {w : Orbital}
    (hw : orbitalValid (.container U) w) (y : Point) :
    ‖(w.value y : ℂ)‖ ≤ Real.sqrt w.bound := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    hw.2.2.2.2.2.1 y, sq_abs (w.value y)]

theorem raw_multiplier_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (w : Orbital) (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      (rawOrbital (.container U) r w (Fin.tail Y) (Y 0) : ℂ)) := by
  obtain ⟨A, hA⟩ := orbital_head_lipschitz U w hw j
  obtain ⟨B, hB⟩ := minimum_cutoff_lipschitz hr U j
  have hc := (Complex.isometry_ofReal.lipschitzWith_iff _).mpr hB
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hh := bounded_mul_lipschitz (A := M) (B := 1) hA hc
    (fun Y => orbital_value_norm_bound hw (Y 0)) (fun Y => by
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (THW036.minimumCutoff_nonneg _ _ _ _)]
      exact THW036.minimumCutoff_le_one _ _ _ _)
  refine ⟨M*B+1*A, ?_⟩
  convert! hh using 1
  simp only [rawOrbital, THW036.minimumCutoff, Complex.ofReal_mul, Function.comp_def]

theorem raw_norm_bound {U : Set Point} {r : ℝ} {w : Orbital} {j : ℕ}
    (hw : orbitalValid (.container U) w) (X : Config j) (y : Point) :
    ‖(rawOrbital (.container U) r w X y : ℂ)‖ ≤ Real.sqrt w.bound := by
  have hs : ‖(rawOrbital (.container U) r w X y : ℂ)‖^2 ≤ w.bound := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (THW036.rawOrbital_sq_le (.container U) r w X y).trans
      (hw.2.2.2.2.2.1 y)
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    norm_nonneg (rawOrbital (.container U) r w X y : ℂ)]

theorem raw_square_lipschitz {r : ℝ} (hr : 0 < r) (U : Set Point)
    (w : Orbital) (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      rawOrbital (.container U) r w (Fin.tail Y) (Y 0) ^ 2) := by
  obtain ⟨C, hC⟩ := raw_multiplier_lipschitz hr U w hw j
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hh := bounded_mul_lipschitz (A := M) (B := M) hC hC
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0))
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0))
  refine ⟨M*C+M*C, LipschitzWith.of_dist_le_mul fun Y Z => ?_⟩
  have h := hh.dist_le_mul Y Z
  have he (Y : Config (j+1)) : (rawOrbital (.container U) r w (Fin.tail Y) (Y 0) : ℂ) *
      (rawOrbital (.container U) r w (Fin.tail Y) (Y 0) : ℂ) =
      ((rawOrbital (.container U) r w (Fin.tail Y) (Y 0) ^ 2 : ℝ) : ℂ) := by
    simp [pow_two]
  simpa only [he, Complex.isometry_ofReal.dist_eq] using h

end SFLean.Full.W.RESID227

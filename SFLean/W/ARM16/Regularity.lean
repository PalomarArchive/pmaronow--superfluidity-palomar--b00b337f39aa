module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW036.Fiber
public import Mathlib.Analysis.Calculus.Rademacher
public import SFLean.W.NIX032.FiniteMinimum

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem normalized_fiber {j : ℕ} {g : Geometry} {r : ℝ} {w : Orbital}
    (hw : orbitalValid g w) (X : Config j) (hm : 3/4 ≤ fiberMass g r w X) :
    Integrable (fun y => normalizedOrbital g r w X y ^ 2) (pointLaw g) ∧
      (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) = 1 :=
  ⟨normalizedOrbital_sq_integrable g r w hw X,
    normalizedOrbital_sq_integral_eq_one g r w X hm⟩

theorem normalized_fiber_of_mass {C0 C : ℝ} (hC : C0 ≤ C)
    (hm : SFLean.Full.Contrib.ARM.TorusMassAt C0)
    (L : OAI.HardSphere.Length) (hL : geometryValid (.torus L))
    (r : ℝ) (w : Orbital) (hr : 0 < r) (hw : orbitalValid (.torus L) w)
    (j : ℕ) (k : ℝ) (hs : C*w.bound*k*r^3 ≤ 1/4)
    (X : Config j) (hX : localOccupancy (.torus L) r w X ≤ k) :
    Integrable (fun y => normalizedOrbital (.torus L) r w X y ^ 2)
      (pointLaw (.torus L)) ∧
      (∫ y, normalizedOrbital (.torus L) r w X y ^ 2 ∂pointLaw (.torus L)) = 1 := by
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hX
  have hs0 : C0*w.bound*k*r^3 ≤ 1/4 := by
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hw.2.2.2.2.1) hk) (pow_nonneg hr.le 3)
  exact normalized_fiber hw X (hm L hL r w hr hw j k hs0 X hX).2

theorem insertionCutoff_lipschitz {r : ℝ} (_hr : 0 < r) :
    LipschitzWith ‖(9*r/10)⁻¹‖₊ (insertionCutoff r) := by
  have hs : LipschitzWith 1 (fun d : ℝ => d - 11*r/10) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  have hd := (lipschitzWith_smul ((9*r/10)⁻¹)).comp hs
  have he : (fun d : ℝ => (9*r/10)⁻¹ • (d - 11*r/10)) =
      (fun d => (d - 11*r/10)/(9*r/10)) := by
    ext d
    simp [div_eq_mul_inv, mul_comm]
  change LipschitzWith _ (fun d => (9*r/10)⁻¹ • (d - 11*r/10)) at hd
  rw [he] at hd
  simpa only [mul_one] using (show LipschitzWith _ (insertionCutoff r) from
    (hd.const_min 1).const_max 0)

theorem torus_distance_lipschitz (L : OAI.HardSphere.Length) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun p : Point × Point => distance (.torus L) p.1 p.2) := by
  have hp : LipschitzWith 1 (fun x : Point =>
      (fun c : Fin 3 => (x c : AddCircle L.val))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro c
    have hc : dist (x c : AddCircle L.val) (y c : AddCircle L.val) ≤ dist (x c) (y c) := by
      rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    exact hc.trans (dist_le_pi_dist x y c)
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1/(2 : ℝ≥0∞)).toReal
  have hq : LipschitzWith E (fun x : Point =>
      WithLp.toLp 2 (fun c : Fin 3 => (x c : AddCircle L.val))) := by
    simpa only [mul_one, Function.comp_def, E] using (PiLp.lipschitzWith_toLp 2
      (fun _ : Fin 3 => AddCircle L.val)).comp hp
  have hd := LipschitzWith.dist.comp
    ((hq.comp LipschitzWith.prod_fst).prodMk (hq.comp LipschitzWith.prod_snd))
  refine ⟨2*E, ?_⟩
  simp only [mul_one, max_self] at hd
  convert hd using 1
  ext p
  exact (PiLp.dist_eq_of_L2
    (WithLp.toLp 2 (fun c : Fin 3 => (p.1 c : AddCircle L.val)))
    (WithLp.toLp 2 (fun c : Fin 3 => (p.2 c : AddCircle L.val)))).symm

theorem minimum_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun Y : Config (j+1) => minimumCutoff (.torus L) r (Fin.tail Y) (Y 0)) := by
  classical
  obtain ⟨D, hD⟩ := torus_distance_lipschitz L
  let f : Option (Fin j) → Config (j+1) → ℝ :=
    fun i Y => i.elim 1 (fun k => insertionCutoff r (distance (.torus L) (Y 0) (Y k.succ)))
  have hf (i : Option (Fin j)) :
      LipschitzWith (‖(9*r/10)⁻¹‖₊ * D) (f i) := by
    cases i with
    | none => exact (LipschitzWith.const (1 : ℝ)).weaken (by positivity)
    | some k =>
      simpa only [f, Option.elim_some, mul_one, max_self, Function.comp_def] using
        (insertionCutoff_lipschitz hr).comp
          (hD.comp ((LipschitzWith.eval (α := fun _ : Fin (j+1) => Point) 0).prodMk
            (LipschitzWith.eval (α := fun _ : Fin (j+1) => Point) k.succ)))
  obtain h := SFLean.Full.W.NIX032.finite_minimum_lipschitz f
    (fun _ => ‖(9*r/10)⁻¹‖₊ * D) hf
  refine ⟨∑ _i : Option (Fin j), ‖(9*r/10)⁻¹‖₊ * D, ?_⟩
  convert h using 1
  ext Y
  rw [minimumCutoff_eq_inf', Finset.inf'_eq_csInf_image]
  simp only [Finset.coe_univ, Set.image_univ, f, Fin.tail]

theorem cons_lipschitz {j : ℕ} (y : Point) :
    LipschitzWith 1 (fun X : Config j => (Fin.cons y X : Config (j+1))) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · simpa only [Fin.cons_succ] using dist_le_pi_dist X Y k

theorem fiberMass_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∃ K : ℝ≥0, LipschitzWith K (fiberMass (j := j) (.torus L) r w) := by
  obtain ⟨K, hK⟩ := minimum_lipschitz (j := j) L hr
  refine ⟨2*K, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  rw [Real.dist_eq, fiberMass, fiberMass,
    ← integral_sub (rawOrbital_sq_integrable _ r w hw X)
      (rawOrbital_sq_integrable _ r w hw Y)]
  have hb (y : Point) : ‖rawOrbital (.torus L) r w X y ^ 2 -
      rawOrbital (.torus L) r w Y y ^ 2‖ ≤
        w.value y ^ 2 * (2*(K : ℝ)*dist X Y) := by
    let a := minimumCutoff (.torus L) r X y
    let b := minimumCutoff (.torus L) r Y y
    have ha : 0 ≤ a ∧ a ≤ 1 :=
      ⟨minimumCutoff_nonneg _ _ _ _, minimumCutoff_le_one _ _ _ _⟩
    have hc : 0 ≤ b ∧ b ≤ 1 :=
      ⟨minimumCutoff_nonneg _ _ _ _, minimumCutoff_le_one _ _ _ _⟩
    have hd : |a-b| ≤ (K : ℝ)*dist X Y := by
      simpa only [Function.comp_def, Fin.tail_cons, Fin.cons_zero, mul_one, Real.dist_eq,
        a, b] using
        (hK.comp (cons_lipschitz y)).dist_le_mul X Y
    have hs : |a^2-b^2| ≤ 2*(K : ℝ)*dist X Y := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a+b), mul_comm (a+b)]
      calc
        |a-b| * (a+b) ≤ |a-b| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ ≤ _ := by nlinarith
    change |(w.value y*a)^2-(w.value y*b)^2| ≤ _
    rw [mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have h := norm_integral_le_of_norm_le
    (hw.2.2.1.mul_const (2*(K : ℝ)*dist X Y)) (Eventually.of_forall hb)
  rw [integral_mul_const, hw.2.2.2.1, one_mul] at h
  simpa only [Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_ofNat] using h

theorem inverseRoot_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∃ K : ℝ≥0, LipschitzWith K (fun X : Config j =>
      (max (Real.sqrt (fiberMass (.torus L) r w X)) (1/2))⁻¹) := by
  obtain ⟨K, hK⟩ := fiberMass_lipschitz (j := j) L hr w hw
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => (Real.sqrt t)⁻¹) (Icc (1/4) 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact (contDiffWithinAt_id.sqrt ht0.ne').inv (Real.sqrt_pos.mpr ht0).ne'
  obtain ⟨D, hD⟩ := hc.exists_lipschitzOnWith (by norm_num)
    (convex_Icc _ _) isCompact_Icc
  have hm (X : Config j) : max (fiberMass (.torus L) r w X) (1/4) ∈ Icc (1/4 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (fiberMass_le_one _ _ _ hw X) (by norm_num)⟩
  refine ⟨D*K, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  have hs (X : Config j) :
      Real.sqrt (max (fiberMass (.torus L) r w X) (1/4)) =
        max (Real.sqrt (fiberMass (.torus L) r w X)) (1/2) := by
    rw [Real.sqrt_monotone.map_max]
    norm_num
  calc
    _ = dist ((Real.sqrt (max (fiberMass (.torus L) r w X) (1/4)))⁻¹)
        ((Real.sqrt (max (fiberMass (.torus L) r w Y) (1/4)))⁻¹) := by rw [hs, hs]
    _ ≤ (D : ℝ) * dist (max (fiberMass (.torus L) r w X) (1/4))
        (max (fiberMass (.torus L) r w Y) (1/4)) := hD.dist_le_mul _ (hm X) _ (hm Y)
    _ ≤ (D : ℝ) * ((K : ℝ)*dist X Y) :=
      mul_le_mul_of_nonneg_left ((hK.max_const (1/4)).dist_le_mul X Y) D.coe_nonneg
    _ = _ := by simp [mul_assoc]

def cutoffRatio {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (Y : Config (j+1)) : ℝ :=
  minimumCutoff (.torus L) r (Fin.tail Y) (Y 0) /
    max (Real.sqrt (fiberMass (.torus L) r w (Fin.tail Y))) (1/2)

theorem cutoffRatio_abs_le {j : ℕ} (L : OAI.HardSphere.Length)
    (r : ℝ) (w : Orbital) (Y : Config (j+1)) : |cutoffRatio L r w Y| ≤ 2 := by
  have hden := normalizedOrbital_denominator_pos (.torus L) r w (Fin.tail Y)
  rw [cutoffRatio, abs_div, abs_of_pos hden,
    abs_of_nonneg (minimumCutoff_nonneg _ _ _ _), div_le_iff₀ hden]
  have hh := le_max_right (Real.sqrt (fiberMass (.torus L) r w (Fin.tail Y))) (1/2)
  nlinarith [minimumCutoff_le_one (.torus L) r (Fin.tail Y) (Y 0)]

theorem tail_lipschitz {j : ℕ} :
    LipschitzWith 1 (Fin.tail : Config (j+1) → Config j) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist X Y i.succ

theorem cutoffRatio_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffRatio (j := j) L r w) := by
  obtain ⟨K, hK⟩ := minimum_lipschitz (j := j) L hr
  obtain ⟨D, hD⟩ := inverseRoot_lipschitz (j := j) L hr w hw
  have hDt : LipschitzWith D (fun Y : Config (j+1) =>
      (max (Real.sqrt (fiberMass (.torus L) r w (Fin.tail Y))) (1/2))⁻¹) := by
    simpa only [mul_one, Function.comp_def] using hD.comp tail_lipschitz
  refine ⟨D+2*K, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  let a := fun Z : Config (j+1) => minimumCutoff (.torus L) r (Fin.tail Z) (Z 0)
  let b := fun Z : Config (j+1) =>
    (max (Real.sqrt (fiberMass (.torus L) r w (Fin.tail Z))) (1/2))⁻¹
  have ha (Z) : |a Z| ≤ 1 := by
    rw [abs_of_nonneg (minimumCutoff_nonneg _ _ _ _)]
    exact minimumCutoff_le_one _ _ _ _
  have hb (Z) : |b Z| ≤ 2 := by
    have hp := normalizedOrbital_denominator_pos (.torus L) r w (Fin.tail Z)
    rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [le_max_right (Real.sqrt (fiberMass (.torus L) r w (Fin.tail Z))) (1/2)]
  change dist (a X*b X) (a Y*b Y) ≤ _
  rw [Real.dist_eq]
  calc
    |a X*b X-a Y*b Y| = |a X*(b X-b Y)+(a X-a Y)*b Y| := by congr 1; ring
    _ ≤ |a X| * |b X-b Y| + |a X-a Y| * |b Y| := by
      simpa only [abs_mul] using abs_add_le (a X*(b X-b Y)) ((a X-a Y)*b Y)
    _ ≤ 1*((D : ℝ)*dist X Y)+((K : ℝ)*dist X Y)*2 := by
      gcongr
      · exact ha X
      · exact hDt.dist_le_mul X Y
      · exact hK.dist_le_mul X Y
      · exact hb Y
    _ = _ := by push_cast; ring

theorem normalizedOrbital_eq_ratio {j : ℕ} (L : OAI.HardSphere.Length)
    (r : ℝ) (w : Orbital) (Y : Config (j+1)) :
    normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) =
      w.value (Y 0)*cutoffRatio L r w Y := by
  simp only [normalizedOrbital, rawOrbital_eq_mul_minimumCutoff, cutoffRatio]
  ring

end SFLean.Full.W.ARM16

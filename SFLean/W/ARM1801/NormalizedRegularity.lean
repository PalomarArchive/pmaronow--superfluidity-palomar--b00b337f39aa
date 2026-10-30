module

public import SFLean.W.ARM1801.RawRegularity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM1801

theorem cons_dist_le {j : ℕ} (X Z : Config j) (y : Point) :
    dist (Fin.cons y X : Config (j+1)) (Fin.cons y Z) ≤ dist X Z := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using (dist_nonneg : 0 ≤ dist X Z)
  · exact dist_le_pi_dist X Z k

theorem tail_lipschitz (j : ℕ) :
    LipschitzWith 1 (Fin.tail : Config (j+1) → Config j) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Z
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist X Z i.succ

theorem raw_norm_bound {L : OAI.HardSphere.Length} {r : ℝ} {w : Orbital} {j : ℕ}
    (hw : orbitalValid (.torus L) w) (X : Config j) (y : Point) :
    ‖(rawOrbital (.torus L) r w X y : ℂ)‖ ≤ Real.sqrt w.bound := by
  have hs : ‖(rawOrbital (.torus L) r w X y : ℂ)‖^2 ≤ w.bound := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (SFLean.Full.W.THW036.rawOrbital_sq_le (.torus L) r w X y).trans
      (hw.2.2.2.2.2.1 y)
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    norm_nonneg (rawOrbital (.torus L) r w X y : ℂ)]

theorem raw_square_lipschitz {r : ℝ} (hr : 0 < r) (L : OAI.HardSphere.Length)
    (w : Orbital) (hw : orbitalValid (.torus L) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      rawOrbital (.torus L) r w (Fin.tail Y) (Y 0) ^ 2) := by
  obtain ⟨C, hC⟩ := raw_multiplier_lipschitz hr L w hw j
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hh := bounded_mul_lipschitz (A := M) (B := M) hC hC
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0))
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0))
  refine ⟨M*C+M*C, LipschitzWith.of_dist_le_mul fun Y Z => ?_⟩
  have h := hh.dist_le_mul Y Z
  have he (Y : Config (j+1)) : (rawOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ) *
      (rawOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ) =
      ((rawOrbital (.torus L) r w (Fin.tail Y) (Y 0) ^ 2 : ℝ) : ℂ) := by
    simp [pow_two]
  simpa only [he, Complex.isometry_ofReal.dist_eq] using h

theorem fiber_mass_lipschitz {r : ℝ} (hr : 0 < r) (L : OAI.HardSphere.Length)
    (w : Orbital) (hw : orbitalValid (.torus L) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fiberMass (j := j) (.torus L) r w) := by
  letI := SFLean.Full.W.ARM18.torusPointFinite L
  obtain ⟨C, hC⟩ := raw_square_lipschitz hr L w hw j
  let M : ℝ≥0 := ⟨(pointLaw (.torus L)).real univ, measureReal_nonneg⟩
  refine ⟨C*M, LipschitzWith.of_dist_le_mul fun X Z => ?_⟩
  rw [Real.dist_eq]
  unfold fiberMass
  rw [← integral_sub (SFLean.Full.W.THW036.rawOrbital_sq_integrable (.torus L) r w hw X)
    (SFLean.Full.W.THW036.rawOrbital_sq_integrable (.torus L) r w hw Z)]
  have hb : ∀ᵐ y ∂pointLaw (.torus L),
      ‖rawOrbital (.torus L) r w X y ^ 2 - rawOrbital (.torus L) r w Z y ^ 2‖ ≤
        (C : ℝ) * dist X Z := by
    apply Eventually.of_forall
    intro y
    have h := hC.dist_le_mul (Fin.cons y X) (Fin.cons y Z)
    simp only [Fin.tail_cons, Fin.cons_zero, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (cons_dist_le X Z y) C.coe_nonneg)
  have h := norm_integral_le_of_norm_le_const hb
  change |∫ y, rawOrbital (.torus L) r w X y ^ 2 - rawOrbital (.torus L) r w Z y ^ 2
    ∂pointLaw (.torus L)| ≤ (C : ℝ) * (pointLaw (.torus L)).real univ * dist X Z
  simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

theorem bounded_normalized_lipschitz {α : Type*} [PseudoMetricSpace α]
    {f : α → ℂ} {m : α → ℝ} {K C : ℝ≥0} {B c : ℝ}
    (hf : LipschitzWith K f) (hm : LipschitzWith C m)
    (hB : ∀ x, ‖f x‖ ≤ B) (hc : 0 < c)
    (hlo : ∀ x, c ≤ m x) (hhi : ∀ x, m x ≤ 1) :
    ∃ D : ℝ≥0, LipschitzWith D (fun x => f x / (Real.sqrt (m x) : ℂ)) := by
  let S : Set (ℂ × ℝ) := Metric.closedBall 0 B ×ˢ Icc c 1
  have hs : ContDiffOn ℝ 1 (fun p : ℂ × ℝ => p.1 / (Real.sqrt p.2 : ℂ)) S := by
    intro p hp
    have hp0 : 0 < p.2 := hc.trans_le hp.2.1
    have hden : ContDiffWithinAt ℝ 1 (fun q : ℂ × ℝ => (Real.sqrt q.2 : ℂ)) S p :=
      Complex.ofRealCLM.contDiff.comp_contDiffWithinAt
        (contDiffWithinAt_snd.sqrt hp0.ne')
    simpa only [div_eq_mul_inv] using
      contDiffWithinAt_fst.mul (hden.fun_inv
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp0).ne'))
  obtain ⟨D, hD⟩ := hs.exists_lipschitzOnWith (by norm_num)
    ((convex_closedBall (0 : ℂ) B).prod (convex_Icc c 1))
    ((isCompact_closedBall (0 : ℂ) B).prod isCompact_Icc)
  have hmem (x : α) : (f x, m x) ∈ S :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hB x, hlo x, hhi x⟩
  refine ⟨D * max K C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  calc
    dist (f x / (Real.sqrt (m x) : ℂ)) (f y / (Real.sqrt (m y) : ℂ)) ≤
        (D : ℝ) * dist (f x, m x) (f y, m y) := hD.dist_le_mul _ (hmem x) _ (hmem y)
    _ ≤ (D : ℝ) * ((max K C : ℝ≥0) * dist x y) :=
      mul_le_mul_of_nonneg_left ((hf.prodMk hm).dist_le_mul x y) D.coe_nonneg
    _ = _ := by simp [mul_assoc]

theorem sqrt_clipped_mass (z : ℝ) (hz : 0 ≤ z) :
    Real.sqrt (max z (1/4)) = max (Real.sqrt z) (1/2) := by
  by_cases h : 1/4 ≤ z
  · have hs : (1/2 : ℝ) ≤ Real.sqrt z := by
      nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg z]
    rw [max_eq_left h, max_eq_left hs]
  · have hs : Real.sqrt z ≤ (1/2 : ℝ) := by
      nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg z]
    rw [max_eq_right (le_of_not_ge h), max_eq_right hs]
    norm_num

theorem NormalizedMultiplierLipschitzStatement_holds : NormalizedMultiplierLipschitzStatement := by
  intro L r w j hr hw
  obtain ⟨K, hK⟩ := raw_multiplier_lipschitz hr L w hw j
  obtain ⟨C, hC⟩ := fiber_mass_lipschitz hr L w hw j
  let m : Config (j+1) → ℝ := fun Y => max (fiberMass (.torus L) r w (Fin.tail Y)) (1/4)
  have hm : LipschitzWith C m := by
    simpa only [mul_one, m, Function.comp_def] using
      (hC.comp (tail_lipschitz j)).max_const (1/4)
  obtain ⟨D, hD⟩ := bounded_normalized_lipschitz hK hm
    (fun Y => raw_norm_bound hw (Fin.tail Y) (Y 0)) (by norm_num : (0 : ℝ) < 1/4)
    (fun _ => le_max_right _ _) (fun Y => max_le
      (SFLean.Full.W.THW036.fiberMass_le_one (.torus L) r w hw (Fin.tail Y)) (by norm_num))
  refine ⟨D, ?_⟩
  convert! hD using 1
  funext Y
  simp only [insertionMultiplier, normalizedOrbital, Complex.ofReal_div, m,
    sqrt_clipped_mass _ (SFLean.Full.W.THW036.fiberMass_nonneg (.torus L) r w (Fin.tail Y))]

end SFLean.Full.W.ARM1801

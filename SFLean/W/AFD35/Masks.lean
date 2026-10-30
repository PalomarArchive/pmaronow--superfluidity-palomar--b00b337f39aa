module

public import SFLean.W.AFD35.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def shellAngle (g : Geometry) (A : Finset Site) (h : ℝ) (x : Point) : ℝ :=
  Real.pi * min (max (distanceTo g A x - h - 1/4) 0) (1/2)

def shellMasks (g : Geometry) (A : Finset Site) (h : ℝ) : Masks :=
  ⟨fun x => Real.cos (shellAngle g A h x), fun x => Real.sin (shellAngle g A h x)⟩

def maskLip : NNReal := ‖Real.pi‖₊ * distanceLip

theorem shellAngle_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (h : ℝ) :
    LipschitzWith maskLip (shellAngle g A h) := by
  have hs : LipschitzWith distanceLip (fun x => distanceTo g A x - h - 1/4) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using
      (lipschitz_distanceTo g A hA).dist_le_mul x y
  have hc := (hs.max_const 0).min_const (1/2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ = |Real.pi| * dist (min (max (distanceTo g A x-h-1/4) 0) (1/2))
        (min (max (distanceTo g A y-h-1/4) 0) (1/2)) := by
      simp only [shellAngle, Real.dist_eq, ← mul_sub, abs_mul]
    _ ≤ |Real.pi| * ((distanceLip : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (hc.dist_le_mul x y) (abs_nonneg _)
    _ = _ := by simp [maskLip, Real.norm_eq_abs, mul_assoc]

theorem shellMasks_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (h : ℝ) :
    LipschitzWith maskLip (shellMasks g A h).inside ∧
      LipschitzWith maskLip (shellMasks g A h).outside := by
  constructor
  · simpa [shellMasks, Function.comp_def] using Real.lipschitzWith_cos.comp (shellAngle_lipschitz g A hA h)
  · simpa [shellMasks, Function.comp_def] using Real.lipschitzWith_sin.comp (shellAngle_lipschitz g A hA h)

theorem shellAngle_zero (g : Geometry) (A : Finset Site) (h : ℝ) (x : Point)
    (hx : distanceTo g A x ≤ h+1/4) : shellAngle g A h x = 0 := by
  have he : distanceTo g A x - h - 1/4 ≤ 0 := by linarith
  unfold shellAngle
  rw [max_eq_right he]
  norm_num

theorem shellAngle_half_pi (g : Geometry) (A : Finset Site) (h : ℝ) (x : Point)
    (hx : h+3/4 ≤ distanceTo g A x) : shellAngle g A h x = Real.pi/2 := by
  have he : 1/2 ≤ max (distanceTo g A x - h - 1/4) 0 :=
    (by linarith : 1/2 ≤ distanceTo g A x-h-1/4).trans (le_max_left _ _)
  simp only [shellAngle, min_eq_right he]
  ring

theorem shellMasks_periodic (g : Geometry) (A : Finset Site) (h : ℝ) :
    periodicReal g 1 (fun X => (shellMasks g A h).inside (X 0)) ∧
      periodicReal g 1 (fun X => (shellMasks g A h).outside (X 0)) := by
  cases g with
  | container U => exact ⟨True.intro, True.intro⟩
  | torus L =>
    constructor <;> intro z X <;>
      simp only [shellMasks, shellAngle, distanceTo_translate L A (z 0) (X 0)]

theorem shellMasks_partition (g : Geometry) (A : Finset Site) (h : ℝ) (x : Point) :
    (shellMasks g A h).inside x ^ 2 + (shellMasks g A h).outside x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem shellMasks_tsupport (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (h : ℝ) :
    tsupport (shellMasks g A h).inside ⊆ {x | distanceTo g A x ≤ h+3/4} := by
  apply closure_minimal
  · intro x hx
    by_contra hd
    have he := shellAngle_half_pi g A h x (le_of_not_ge hd)
    exact hx (by simp [shellMasks, he])
  · exact isClosed_le (lipschitz_distanceTo g A hA).continuous continuous_const

theorem shellMasks_cost_zero (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (h : ℝ) (x : Point) (hx : distanceTo g A x ≤ h ∨ h+1 ≤ distanceTo g A x) :
    maskCost (shellMasks g A h) x = 0 := by
  have hc := (lipschitz_distanceTo g A hA).continuous.continuousAt (x := x)
  rcases hx with hx | hx
  · have he : ∀ᶠ y in 𝓝 x, distanceTo g A y < h+1/4 :=
      hc.eventually (gt_mem_nhds (by linarith : distanceTo g A x < h+1/4))
    have hi : (shellMasks g A h).inside =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [he] with y hy
      simp [shellMasks, shellAngle_zero g A h y hy.le]
    have ho : (shellMasks g A h).outside =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [he] with y hy
      simp [shellMasks, shellAngle_zero g A h y hy.le]
    simp [maskCost, hi.fderiv_eq, ho.fderiv_eq]
  · have he : ∀ᶠ y in 𝓝 x, h+3/4 < distanceTo g A y :=
      hc.eventually (lt_mem_nhds (by linarith : h+3/4 < distanceTo g A x))
    have hi : (shellMasks g A h).inside =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [he] with y hy
      simp [shellMasks, shellAngle_half_pi g A h y hy.le]
    have ho : (shellMasks g A h).outside =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [he] with y hy
      simp [shellMasks, shellAngle_half_pi g A h y hy.le]
    simp [maskCost, hi.fderiv_eq, ho.fderiv_eq]

theorem shellMasks_cost_le (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (h C : ℝ) (hC : 6*(maskLip : ℝ)^2 ≤ C) (x : Point) :
    maskCost (shellMasks g A h) x ≤
      if h < distanceTo g A x ∧ distanceTo g A x < h+1 then C else 0 := by
  split_ifs with hx
  · obtain ⟨hi, ho⟩ := shellMasks_lipschitz g A hA h
    exact (THW061.maskCost_le _ _ hi ho x).trans hC
  · rw [shellMasks_cost_zero g A hA h x (by
      simpa only [not_and_or, not_lt] using hx)]

end SFLean.Full.W.AFD35

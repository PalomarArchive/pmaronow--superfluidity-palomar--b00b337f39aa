module

public import SFLean.W.UFK28S.PeriodicExitGeometry
public import SFLean.W.UFK21S.FreePeriodic
public import SFLean.W.UFK07S.Tiling

@[expose] public section

/-! Pointwise control of the exit-killed part of the literal periodic bridge kernel when
the terminal point lies in a compact subset of the open set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK28O

open Operators Contrib.BHYP Contrib.HFKA Defs.Paths

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

def startPt (x : Periodic ι L) : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)

def endPt (y : Periodic ι L) (k : ι → ℤ) : Euclidean ι :=
  WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))

/-- Survival probability of the projected bridge. -/
def survProb (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Duration) (X Y : Euclidean ι) : ℝ :=
  ∫ noise, pathWeight G (fun _ => 0) t
    (fun s => periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i)) ∂bridgeNoiseLaw ι

def exitTerm (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Duration) (x y : Periodic ι L)
    (k : ι → ℤ) : ℝ :=
  gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) *
    (1 - survProb ι L κ G t (startPt ι L x) (endPt ι L y k))

theorem noise_prob : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
  unfold bridgeNoiseLaw Defs.Paths.noiseLaw
  infer_instance

theorem survSet_measurable (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration)
    (X Y : Euclidean ι) :
    MeasurableSet {noise : ι → Noise |
      ∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G} := by
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := Time) hG
  have h2 := h.measurableSet.preimage (W.HFKA.measurable_periodicBridgePath ι L κ t X Y)
  simp only [Set.preimage_ofPred_eq, Set.range_subset_iff] at h2
  exact h2

theorem survProb_eq (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration)
    (X Y : Euclidean ι) :
    survProb ι L κ G t X Y = (bridgeNoiseLaw ι).real {noise : ι → Noise |
      ∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G} := by
  rw [← integral_indicator_one (survSet_measurable ι L κ G hG t X Y), survProb]
  congr 1
  funext noise
  by_cases h : ∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G
  · rw [Set.indicator_of_mem (show noise ∈ {noise : ι → Noise |
      ∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G} from h)]
    simp [pathWeight, h]
  · rw [Set.indicator_of_notMem (show noise ∉ {noise : ι → Noise |
      ∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G} from h)]
    unfold pathWeight
    split_ifs with h'
    · exact absurd h' h
    · rfl

theorem survProb_nonneg (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration)
    (X Y : Euclidean ι) : 0 ≤ survProb ι L κ G t X Y := by
  rw [survProb_eq ι L κ G hG]
  exact measureReal_nonneg

theorem one_sub_survProb (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration)
    (X Y : Euclidean ι) :
    1 - survProb ι L κ G t X Y = (bridgeNoiseLaw ι).real {noise : ι → Noise |
      ¬∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G} := by
  have := noise_prob ι
  rw [survProb_eq ι L κ G hG]
  change _ = (bridgeNoiseLaw ι).real {noise : ι → Noise |
      ∀ s, periodicProject ι L (fun i => bridgePoint ι κ t X Y noise s i) ∈ G}ᶜ
  rw [measureReal_compl (survSet_measurable ι L κ G hG t X Y)]
  simp

theorem survProb_le_one (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Duration)
    (X Y : Euclidean ι) : survProb ι L κ G t X Y ≤ 1 := by
  have h := one_sub_survProb ι L κ G hG t X Y
  have h0 : 0 ≤ 1 - survProb ι L κ G t X Y := by rw [h]; exact measureReal_nonneg
  linarith

theorem exitTerm_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) (x y : Periodic ι L) (k : ι → ℤ) :
    0 ≤ exitTerm ι L κ G t x y k :=
  mul_nonneg (W.HFKA.gaussianDensity_nonneg ι κ hκ t _ _)
    (sub_nonneg.mpr (survProb_le_one ι L κ G hG t _ _))

theorem mass_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ univ (fun _ => 0) t x y =
      periodicMass ι L κ G (fun _ => 0) t x y +
        ∑' k, ENNReal.ofReal (exitTerm ι L κ G t x y k) := by
  have := noise_prob ι
  change (∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) *
      survProb ι L κ univ t (startPt ι L x) (endPt ι L y k))) =
    (∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) *
      survProb ι L κ G t (startPt ι L x) (endPt ι L y k))) + _
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  have hp := W.HFKA.gaussianDensity_nonneg ι κ hκ t (startPt ι L x) (endPt ι L y k)
  have hs0 := survProb_nonneg ι L κ G hG t (startPt ι L x) (endPt ι L y k)
  have hs1 := survProb_le_one ι L κ G hG t (startPt ι L x) (endPt ι L y k)
  have hU : survProb ι L κ univ t (startPt ι L x) (endPt ι L y k) = 1 := by
    simp [survProb, pathWeight]
  rw [hU, exitTerm, ← ENNReal.ofReal_add (mul_nonneg hp hs0) (mul_nonneg hp (sub_nonneg.mpr hs1))]
  congr 1
  ring

theorem kernel_diff_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ univ (fun _ => 0) t x y - periodicKernel ι L κ G (fun _ => 0) t x y =
      (((∑' k, ENNReal.ofReal (exitTerm ι L κ G t x y k)).toReal : ℝ) : ℂ) := by
  have hU := W.HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ univ isOpen_univ
    (fun _ => 0) measurable_const 0 le_rfl (by intro _; simp) t x y
  have hGf := W.HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG
    (fun _ => 0) measurable_const 0 le_rfl (by intro _; simp) t x y
  have hs := mass_split ι L κ hκ G hG t x y
  have hR : (∑' k, ENNReal.ofReal (exitTerm ι L κ G t x y k)) ≠ ⊤ := by
    intro h
    apply hU
    rw [hs, h]
    exact add_top _
  rw [HFKA06.periodicKernel_zero_eq ι L κ hκ univ isOpen_univ,
    HFKA06.periodicKernel_zero_eq ι L κ hκ G hG, hs, ENNReal.toReal_add hGf hR]
  push_cast
  ring

theorem project_endPt (y : Periodic ι L) (k : ι → ℤ) :
    periodicProject ι L (fun i => endPt ι L y k i) = y := by
  have h := UFK07S.project_lift ι L (periodicRepresentative ι L y) k
  rw [UFK29.periodicProject_representative] at h
  exact h

theorem scalar_far (a t δ u : ℝ) (ha : 0 < a) (ht : 0 < t) (hu : δ^2 / 4 ≤ u^2) :
    Real.rpow (4 * Real.pi * a * t) (-1/2 : ℝ) * Real.exp (-u^2 / (4 * a * t)) ≤
      Real.sqrt 2 * Real.exp (-δ^2 / (32 * a * t)) *
        (Real.rpow (4 * Real.pi * (2 * a) * t) (-1/2 : ℝ) *
          Real.exp (-u^2 / (4 * (2 * a) * t))) := by
  have hB : 0 < 4 * Real.pi * a * t := by positivity
  have h2 : Real.rpow (4 * Real.pi * (2 * a) * t) (-1/2 : ℝ) =
      Real.rpow 2 (-1/2 : ℝ) * Real.rpow (4 * Real.pi * a * t) (-1/2 : ℝ) := by
    rw [show 4 * Real.pi * (2 * a) * t = 2 * (4 * Real.pi * a * t) by ring]
    exact Real.mul_rpow (by norm_num) hB.le
  have hs : Real.sqrt 2 * Real.rpow 2 (-1/2 : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow]
    change (2 : ℝ) ^ (1/2 : ℝ) * (2 : ℝ) ^ (-1/2 : ℝ) = 1
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have he : Real.exp (-u^2 / (4 * a * t)) ≤
      Real.exp (-δ^2 / (32 * a * t)) * Real.exp (-u^2 / (4 * (2 * a) * t)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hat : 0 < a * t := mul_pos ha ht
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu (le_of_lt (mul_pos hat hat))]
  have hr : 0 ≤ Real.rpow (4 * Real.pi * a * t) (-1/2 : ℝ) := Real.rpow_nonneg hB.le _
  calc
    _ ≤ Real.rpow (4 * Real.pi * a * t) (-1/2 : ℝ) *
        (Real.exp (-δ^2 / (32 * a * t)) * Real.exp (-u^2 / (4 * (2 * a) * t))) :=
      mul_le_mul_of_nonneg_left he hr
    _ = (Real.sqrt 2 * Real.rpow 2 (-1/2 : ℝ)) * (Real.rpow (4 * Real.pi * a * t) (-1/2 : ℝ) *
        (Real.exp (-δ^2 / (32 * a * t)) * Real.exp (-u^2 / (4 * (2 * a) * t)))) := by
      rw [hs, one_mul]
    _ = _ := by rw [h2]; ring

theorem gaussian_far (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration) (X Y : Euclidean ι)
    (i : ι) (δ : ℝ) (hδ : 0 ≤ δ) (hfar : δ / 2 ≤ |X i - Y i|) :
    gaussianDensity ι κ t X Y ≤ Real.sqrt 2 * Real.exp (-δ^2 / (32 * κ i * t.val)) *
      gaussianDensity ι (Function.update κ i (2 * κ i)) t X Y := by
  unfold gaussianDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i,
      Real.rpow (4 * Real.pi * Function.update κ i (2 * κ i) j * t.val) (-1 / 2 : ℝ) *
        Real.exp (-(Y j - X j)^2 / (4 * Function.update κ i (2 * κ i) j * t.val))) =
      ∏ j ∈ Finset.univ.erase i, Real.rpow (4 * Real.pi * κ j * t.val) (-1 / 2 : ℝ) *
        Real.exp (-(Y j - X j)^2 / (4 * κ j * t.val)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, Real.rpow (4 * Real.pi * κ j * t.val) (-1 / 2 : ℝ) *
      Real.exp (-(Y j - X j)^2 / (4 * κ j * t.val)) := by
    refine Finset.prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg ?_ _) (Real.exp_nonneg _)
    have := hκ j
    have := t.property
    positivity
  have hu : δ^2 / 4 ≤ (Y i - X i)^2 := by
    have h1 : δ / 2 ≤ |Y i - X i| := by rwa [abs_sub_comm]
    have h2 : (δ / 2)^2 ≤ |Y i - X i|^2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs] at h2
    linarith
  have h := scalar_far (κ i) t.val δ (Y i - X i) (hκ i) t.property hu
  calc
    _ ≤ (Real.sqrt 2 * Real.exp (-δ^2 / (32 * κ i * t.val)) *
        (Real.rpow (4 * Real.pi * (2 * κ i) * t.val) (-1/2 : ℝ) *
          Real.exp (-(Y i - X i)^2 / (4 * (2 * κ i) * t.val)))) *
        ∏ j ∈ Finset.univ.erase i, Real.rpow (4 * Real.pi * κ j * t.val) (-1 / 2 : ℝ) *
          Real.exp (-(Y j - X j)^2 / (4 * κ j * t.val)) :=
      mul_le_mul_of_nonneg_right h hP
    _ = _ := by ring

end SFLean.Full.W.UFK28O

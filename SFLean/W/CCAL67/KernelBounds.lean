module

public import SFLean.W.CCAL67.Kernel
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL67
open SFLean.Full.Contrib.BHYP

theorem bridgePoint_start (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (noise : ι → Defs.Paths.Noise) :
    bridgePoint ι κ t x y noise Defs.Paths.zeroTime = x := by
  ext i
  change x i + (0 : ℝ) * (y i - x i) + Real.sqrt (2 * κ i * t.val) *
    Defs.Paths.bridge (noise i) Defs.Paths.zeroTime = x i
  rw [Defs.Paths.OAIBridge.bridge_correspondence.1]
  have hz : Defs.Paths.zeroTime = (0 : Defs.Paths.Time) := rfl
  rw [hz, OAI.HardSphere.Wiener.bridge_at_zero]
  ring

theorem bridgePoint_end (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (noise : ι → Defs.Paths.Noise) :
    bridgePoint ι κ t x y noise Defs.Paths.oneTime = y := by
  ext i
  change x i + (1 : ℝ) * (y i - x i) + Real.sqrt (2 * κ i * t.val) *
    Defs.Paths.bridge (noise i) Defs.Paths.oneTime = y i
  rw [Defs.Paths.OAIBridge.bridge_correspondence.1]
  have ho : Defs.Paths.oneTime = (1 : Defs.Paths.Time) := rfl
  rw [ho, OAI.HardSphere.Wiener.bridge_at_one]
  ring

theorem euclideanKernel_zero_left (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) (hx : x ∉ G) :
    euclideanKernel ι κ G V t x y = 0 := by
  have hw (noise : ι → Defs.Paths.Noise) :
      pathWeight G V t (bridgePoint ι κ t x y noise) = 0 := by
    apply ite_eq_right
    intro h
    exact hx (bridgePoint_start ι κ t x y noise ▸ h Defs.Paths.zeroTime)
  simp only [euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

theorem euclideanKernel_zero_right (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) (hy : y ∉ G) :
    euclideanKernel ι κ G V t x y = 0 := by
  have hw (noise : ι → Defs.Paths.Noise) :
      pathWeight G V t (bridgePoint ι κ t x y noise) = 0 := by
    apply ite_eq_right
    intro h
    exact hy (bridgePoint_end ι κ t x y noise ▸ h Defs.Paths.oneTime)
  simp only [euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

theorem gaussianDensity_le_prefactor (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι κ t x y ≤
      ∏ i, Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ) := by
  unfold gaussianDensity
  apply Finset.prod_le_prod₀
  · intro i _
    have hi := hκ i
    have ht := t.property
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  · intro i _
    have hi := hκ i
    have ht := t.property
    have he : Real.exp (-(y i - x i)^2 / (4 * κ i * t.val)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hp : 0 ≤ Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he
      hp

theorem euclideanKernel_real_le (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    (euclideanKernel ι κ G V t x y).re ≤
      (∏ i, Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ)) *
        Real.exp (M * t.val) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hi := HFKA.bridgeWeight_integral_le (bridgeNoiseLaw ι) G hG V hV M hb t _
    (HFKA.measurable_euclideanBridgePath ι κ t x y)
  change gaussianDensity ι κ t x y *
    (∫ noise, pathWeight G V t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι) ≤ _
  exact mul_le_mul (gaussianDensity_le_prefactor ι κ hκ t x y) hi
    (integral_nonneg fun _ => HFKA.pathWeight_nonneg G V t _)
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by
      have hi := hκ i
      have ht := t.property
      positivity) _)

theorem ambientRegion_pointEquiv (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3) :
    DEDUP01.ambientRegion (Contrib.CCAL.pointEquiv ⁻¹' U) = U := by
  ext x
  rfl

theorem rawKernel_support (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ) (X Y : Config j) :
    (X ∉ allowed (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) r j univ ∨
      Y ∉ allowed (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) r j univ) →
        rawKernel U r j W t X Y = 0 := by
  intro h
  unfold rawKernel
  split
  · rename_i ht
    have hdom (Z : Config j) :
        DEDUP01.configAmbient j Z ∈ Operators.containerAllowed j U r ↔
          Z ∈ allowed (.container (Contrib.CCAL.pointEquiv ⁻¹' U)) r j univ := by
      simpa only [ambientRegion_pointEquiv] using
        DEDUP01.configAmbient_allowed (Contrib.CCAL.pointEquiv ⁻¹' U) r j Z
    rcases h with hx | hy
    · rw [euclideanKernel_zero_left _ _ _ _ _ _ _ (fun h => hx ((hdom X).mp h))]
      rfl
    · rw [euclideanKernel_zero_right _ _ _ _ _ _ _ (fun h => hy ((hdom Y).mp h))]
      rfl
  · rfl

theorem rawKernel_bounded (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (hU : IsOpen U) (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : Config j, rawKernel U r j W t X Y ≤ C := by
  obtain ⟨M, _, hb⟩ := flatPotential_bound j W hW
  refine ⟨(∏ _p : Direction j, Real.rpow (4 * Real.pi * 1 * t) (-1 / 2 : ℝ)) *
    Real.exp (M * t), mul_nonneg
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
      (Real.exp_nonneg _), fun X Y => ?_⟩
  simpa only [rawKernel, dite_eq_left ht] using
    euclideanKernel_real_le (Direction j) (fun _ => 1) (fun _ => zero_lt_one)
      (Operators.containerAllowed j U r) ((Operators.containerGeometry j U r hU).1)
      (flatPotential j W) (flatPotential_measurable j W hW) M hb ⟨t, ht⟩
      (DEDUP01.configAmbient j X) (DEDUP01.configAmbient j Y)

end SFLean.Full.W.CCAL67

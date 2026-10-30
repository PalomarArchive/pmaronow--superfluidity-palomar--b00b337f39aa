module

public import SFLean.Full.Thermal.Energy.EntropyInterface
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD12
open SFLean.Full.Thermal.Energy

theorem regionSize_nonneg (g : Geometry) (O : Set Point) :
    0 ≤ regionSize g O := ENNReal.toReal_nonneg

theorem zeroMode_nonneg (g : Geometry) :
    0 ≤ zeroMode g := by
  cases g with
  | torus L => exact (inv_pos.mpr (pow_pos L.property 3)).le
  | container U => exact le_rfl

theorem heat_at_temperature {a C : ℝ} (h : OneParticleHeatStatement a C)
    (ha : 0 < a) (g : Geometry) (hg : geometryValid g) (O : Set Point)
    (hO : IsOpen O) (hvol : pointLaw g (physicalRegion g ∩ O) ≠ ⊤)
    (T : ℝ) (hT : 0 < T) :
    idealHeatSum g O a T ≤
      ENNReal.ofReal (C * regionSize g O * (zeroMode g + Real.rpow T (3/2 : ℝ))) := by
  have ht := h ha g hg O hO hvol T⁻¹ (inv_pos.mpr hT)
  have hp : Real.rpow T⁻¹ (-3/2 : ℝ) = Real.rpow T (3/2 : ℝ) := by
    change (T⁻¹ : ℝ) ^ (-3/2 : ℝ) = T ^ (3/2 : ℝ)
    rw [show (-3/2 : ℝ) = -(3/2 : ℝ) by norm_num,
      Real.rpow_neg_eq_inv_rpow, inv_inv]
  simpa only [idealHeatSum, inv_inv, hp] using ht

theorem exponential_geometric_bound (m : ℕ) :
    Real.exp (-(m+1 : ℝ)) ≤ (1/2 : ℝ)^m := by
  have he : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    Real.exp (-(m+1 : ℝ)) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1/2 : ℝ)^m := pow_le_pow_left₀ (Real.exp_nonneg _) he m

/-- The series step loses at most a factor of two in the heat constant. -/
theorem idealGrandTrace_of_heat {a C : ℝ} (hC : 0 ≤ C)
    (h : OneParticleHeatStatement a C) : IdealGrandTraceStatement a (2*C) := by
  intro ha g hg O hO hvol T hT
  let B : ℝ := C * regionSize g O * (zeroMode g + Real.rpow T (3/2 : ℝ))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (regionSize_nonneg g O))
    (add_nonneg (zeroMode_nonneg g) (Real.rpow_nonneg hT.le _))
  have hheat (m : ℕ) : idealHeatSum g O a (T/(m+1 : ℝ)) ≤ ENNReal.ofReal B := by
    have hn : 0 < (m+1 : ℝ) := by positivity
    have hτ : 0 < T/(m+1 : ℝ) := div_pos hT hn
    refine (heat_at_temperature h ha g hg O hO hvol _ hτ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (regionSize_nonneg g O))
    apply add_le_add le_rfl
    change (T/(m+1 : ℝ)) ^ (3/2 : ℝ) ≤ T ^ (3/2 : ℝ)
    apply Real.rpow_le_rpow hτ.le _ (by norm_num)
    apply (div_le_iff₀ hn).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hfinite (m : ℕ) : idealHeatSum g O a (T/(m+1 : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hheat m)
  have hterm0 (m : ℕ) : 0 ≤ idealGrandTerm g O a T m := by
    unfold idealGrandTerm
    positivity
  have hterm (m : ℕ) : idealGrandTerm g O a T m ≤ B * (1/2 : ℝ)^m := by
    have hr : (idealHeatSum g O a (T/(m+1 : ℝ))).toReal ≤ B := by
      simpa only [ENNReal.toReal_ofReal hB] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hheat m)
    have hn : 0 < (m+1 : ℝ) := by positivity
    have hc : Real.exp (-(m+1 : ℝ))/(m+1 : ℝ) ≤ (1/2 : ℝ)^m := by
      calc
        _ ≤ Real.exp (-(m+1 : ℝ)) := by
          apply (div_le_iff₀ hn).mpr
          nlinarith [Real.exp_nonneg (-(m+1 : ℝ)), Nat.cast_nonneg (α := ℝ) m]
        _ ≤ (1/2 : ℝ)^m := exponential_geometric_bound m
    unfold idealGrandTerm
    calc
      _ ≤ ((1/2 : ℝ)^m) * B := mul_le_mul hc hr ENNReal.toReal_nonneg (by positivity)
      _ = _ := mul_comm _ _
  have henv : Summable (fun m : ℕ => B * (1/2 : ℝ)^m) :=
    summable_geometric_two.mul_left B
  have hsum : Summable (idealGrandTerm g O a T) :=
    Summable.of_nonneg_of_le hterm0 hterm henv
  refine ⟨hfinite, hsum, ?_⟩
  calc
    _ ≤ ∑' m : ℕ, B * (1/2 : ℝ)^m := hsum.tsum_le_tsum hterm henv
    _ = B * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ = _ := by dsimp only [B]; ring

end SFLean.Full.W.AFD12

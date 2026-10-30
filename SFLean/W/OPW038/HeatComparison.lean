module

public import SFLean.Full.Operators.Heat
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Twisted heat comparison through extended-real variational levels. -/

noncomputable section

open Set
open scoped ENNReal

namespace SFLean.Full.W.OPW038

open SFLean.Full.Operators

def affineOrderIso (α β : ℝ) (hα : 0 < α) : EReal ≃o EReal :=
  ((OrderIso.mulLeft₀ α hα).trans (OrderIso.addRight β)).withTopCongr.withBotCongr

theorem affineOrderIso_coe (α β : ℝ) (hα : 0 < α) (x : ℝ) :
    affineOrderIso α β hα (x : EReal) = ((α * x + β : ℝ) : EReal) := rfl

section Minmax

variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

theorem levelSup_affine_le (s : J → H) (p q : J → ℝ)
    (E : Submodule ℂ J) (α β : ℝ) (hα : 0 < α)
    (h : ∀ u ∈ E, ‖s u‖ = 1 → α * p u + β ≤ q u) :
    affineOrderIso α β hα (levelSup s p E) ≤ levelSup s q E := by
  rw [levelSup, (affineOrderIso α β hα).map_sSup]
  refine iSup_le fun r => iSup_le fun hr => ?_
  rcases hr with ⟨u, hu, hnorm, rfl⟩
  exact (EReal.coe_le_coe (h u hu hnorm)).trans (le_sSup ⟨u, hu, hnorm, rfl⟩)

theorem minmax_affine_le (s : J → H) (D : Set J) (p q : J → ℝ)
    (α β : ℝ) (hα : 0 < α)
    (h : ∀ u ∈ D, α * p u + β * ‖s u‖ ^ 2 ≤ q u) (k : ℕ) :
    affineOrderIso α β hα (minmax s D p k) ≤ minmax s D q k := by
  apply le_sInf
  rintro _ ⟨E, hfinite, hdim, hD, rfl⟩
  calc
    affineOrderIso α β hα (minmax s D p k) ≤
        affineOrderIso α β hα (levelSup s p E) :=
      (affineOrderIso α β hα).monotone (sInf_le ⟨E, hfinite, hdim, hD, rfl⟩)
    _ ≤ levelSup s q E := levelSup_affine_le s p q E α β hα (by
      intro u hu hnorm
      simpa only [hnorm, one_pow, mul_one] using h u (hD hu))

end Minmax

theorem heatWeight_antitone (t : ℝ) (ht : 0 ≤ t) : Antitone (heatWeight t) := by
  intro x y h
  induction x <;> induction y <;> simp_all [heatWeight]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht)

theorem heatWeight_affine (α β t : ℝ) (hα : 0 < α) (e : EReal) :
    heatWeight t (affineOrderIso α β hα e) =
      ENNReal.ofReal (Real.exp (-t * β)) * heatWeight (t * α) e := by
  induction e
  · simp only [OrderIso.map_bot, heatWeight, bot_ne_top, ite_false, ite_true]
    rw [ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))]
  · rw [affineOrderIso_coe]
    simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ite_false, EReal.toReal_coe]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  · simp [heatWeight, (affineOrderIso α β hα).map_top]

section Heat

variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

theorem heatSum_affine_le (s : J → H) (D : Set J) (p q : J → ℝ)
    (α β : ℝ) (hα : 0 < α)
    (h : ∀ u ∈ D, α * p u + β * ‖s u‖ ^ 2 ≤ q u) (t : ℝ) (ht : 0 ≤ t) :
    heatSum s D q t ≤
      ENNReal.ofReal (Real.exp (-t * β)) * heatSum s D p (t * α) := by
  unfold heatSum
  calc
    (∑' k, heatWeight t (minmax s D q k)) ≤
        ∑' k, ENNReal.ofReal (Real.exp (-t * β)) *
          heatWeight (t * α) (minmax s D p k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← heatWeight_affine α β t hα]
      exact heatWeight_antitone t ht (minmax_affine_le s D p q α β hα h k)
    _ = _ := ENNReal.tsum_mul_left

end Heat

theorem TorusTwistedHeatComparisonStatement_holds :
    SFLean.Full.Operators.TorusTwistedHeatComparisonStatement := by
  intro hcomp N L a ϑ t ht
  let c : ℝ := (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2
  have hform : ∀ u ∈ torusFormDomain N L a,
      (1 / 2 : ℝ) * kinetic u + (-c) * ‖scalar u‖ ^ 2 ≤ twisted ϑ u := by
    intro u _hu
    dsimp only [c]
    have hbound := (hcomp N L ϑ u).2
    rw [show 2 * (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 =
      2 * ((N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2) by ring] at hbound
    linarith only [hbound]
  have hheat := heatSum_affine_le scalar (torusFormDomain N L a) kinetic (twisted ϑ)
    (1 / 2) (-c) (by norm_num) hform t ht.le
  have hexp : -t * -c = t * (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 := by
    dsimp only [c]
    ring
  rw [hexp, show t * (1 / 2) = t / 2 by ring] at hheat
  exact hheat

end SFLean.Full.W.OPW038

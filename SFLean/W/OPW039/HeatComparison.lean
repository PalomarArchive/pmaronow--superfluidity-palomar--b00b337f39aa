module

public import SFLean.Full.Operators.Heat
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW039

def affineLevelIso (α β : ℝ) (hα : 0 < α) : EReal ≃o EReal :=
  ((OrderIso.mulLeft₀ α hα).trans (OrderIso.addRight β)).withTopCongr.withBotCongr

theorem affineLevelIso_coe (α β : ℝ) (hα : 0 < α) (x : ℝ) :
    affineLevelIso α β hα (x : EReal) = ((α * x + β : ℝ) : EReal) := rfl

section Minmax
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

theorem minmax_affine_iso (s : J → H) (D : Set J) (q p : J → ℝ)
    (α β : ℝ) (hα : 0 < α)
    (hqp : ∀ u ∈ D, α * p u + β * ‖s u‖ ^ 2 ≤ q u) (k : ℕ) :
    affineLevelIso α β hα (minmax s D p k) ≤ minmax s D q k := by
  let f := affineLevelIso α β hα
  have hsup (E : Submodule ℂ J) (hE : (E : Set J) ⊆ D) :
      f (levelSup s p E) ≤ levelSup s q E := by
    rw [levelSup, f.map_sSup]
    refine iSup₂_le fun r hr => ?_
    obtain ⟨u, hu, hn, rfl⟩ := hr
    have hb : α * p u + β ≤ q u := by simpa [hn] using hqp u (hE hu)
    exact (EReal.coe_le_coe_iff.mpr hb).trans (le_sSup ⟨u, hu, hn, rfl⟩)
  apply le_sInf
  rintro r ⟨E, hfin, hrank, hE, rfl⟩
  have hp : minmax s D p k ≤ levelSup s p E := sInf_le ⟨E, hfin, hrank, hE, rfl⟩
  exact (f.monotone hp).trans (hsup E hE)

end Minmax

theorem heatWeight_affine (e f : EReal) (C t : ℝ) (ht : 0 < t)
    (h : affineLevelIso (1 / 2) (-C) (by norm_num) e ≤ f) :
    heatWeight t f ≤ ENNReal.ofReal (Real.exp (t * C)) * heatWeight (t / 2) e := by
  have hpos : ENNReal.ofReal (Real.exp (t * C)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  cases e with
  | bot => simp [heatWeight, ENNReal.mul_top, hpos]
  | top =>
    have hf : f = ⊤ := top_le_iff.mp (by simpa using h)
    simp [hf, heatWeight]
  | coe x =>
    cases f with
    | bot =>
      have hh : ((1 / 2 * x + -C : ℝ) : EReal) ≤ ⊥ := h
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp hh))
    | top => simp [heatWeight]
    | coe y =>
      have hxy : 1 / 2 * x + -C ≤ y := EReal.coe_le_coe_iff.mp h
      simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
        EReal.toReal_coe]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith

theorem rotating_lower (hangular : ContainerAngularBoundStatement)
    (N : ℕ) (U : Set R3) (a : ℝ) (n center : R3) (R ω : ℝ)
    (hR : 0 ≤ R) (hn : ‖n‖ = 1) (hU : ∀ x ∈ U, ‖x - center‖ ≤ R)
    (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a) :
    1 / 2 * kinetic u + (-(ω ^ 2 * (N : ℝ) * R ^ 2 / 2)) * ‖scalar u‖ ^ 2 ≤
      rotating n center ω u := by
  have hk : 0 ≤ kinetic u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hω : ω = 0
  · simp only [hω, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, neg_zero,
      zero_mul, add_zero, rotating, zero_mul, sub_zero]
    linarith
  have hwabs : |ω| ≠ 0 := abs_ne_zero.mpr hω
  have hε : 0 < 1 / (2 * |ω|) := by positivity
  have hb := hangular N U a n center R hR hn hU u hu (1 / (2 * |ω|)) hε
  have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg ω)
  have hc : |ω| * (1 / (2 * |ω|) * kinetic u +
      (N : ℝ) * R ^ 2 / (4 * (1 / (2 * |ω|))) * ‖scalar u‖ ^ 2) =
      kinetic u / 2 + (ω ^ 2 * (N : ℝ) * R ^ 2 / 2) * ‖scalar u‖ ^ 2 := by
    rw [← sq_abs ω]
    field_simp
    ring
  rw [hc] at hm
  have hs : ω * (angularPair n center u u).re ≤
      |ω| * |(angularPair n center u u).re| := by
    simpa only [abs_mul] using le_abs_self (ω * (angularPair n center u u).re)
  unfold rotating
  linarith

theorem ContainerRotatingHeatComparisonStatement_holds :
    SFLean.Full.Operators.ContainerRotatingHeatComparisonStatement := by
  intro hangular N U a n center R ω t hR hn hU ht
  let C : ℝ := ω ^ 2 * (N : ℝ) * R ^ 2 / 2
  have hlevel := minmax_affine_iso scalar (containerFormDomain N U a)
    (rotating n center ω) kinetic (1 / 2) (-C) (by norm_num)
    (rotating_lower hangular N U a n center R ω hR hn hU)
  have htime : t * ω ^ 2 * (N : ℝ) * R ^ 2 / 2 = t * C := by dsimp [C]; ring
  rw [htime]
  unfold heatSum
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k => heatWeight_affine _ _ C t ht (hlevel k)

end SFLean.Full.W.OPW039

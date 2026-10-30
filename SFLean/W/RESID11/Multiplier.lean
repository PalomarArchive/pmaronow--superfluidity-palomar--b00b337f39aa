module

public import SFLean.W.ACAL40.Domain
public import SFLean.W.THW019.FormLinearity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID11

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem log_lipschitzOn : LipschitzOnWith 1 Real.log (Ici 1) := by
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
  · intro x hx
    exact Real.differentiableAt_log (by have : 1 ≤ x := hx; linarith)
  · intro x hx
    change ‖deriv Real.log x‖ ≤ (1 : ℝ)
    rw [Real.deriv_log, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by have : 1 ≤ x := hx; linarith))]
    exact inv_le_one_of_one_le₀ (show 1 ≤ x from hx)
  · exact convex_Ici _

theorem log_shift_lipschitz {E : Type*} [PseudoMetricSpace E]
    {B : E → ℝ} {K : ℝ≥0} (hB : LipschitzWith K B)
    (hb : ∀ x, |B x| ≤ 1) : LipschitzWith K (fun x => Real.log (B x + 2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : B x + 2 ∈ Ici 1 := by
    change 1 ≤ B x + 2
    have := (abs_le.mp (hb x)).1
    linarith
  have hy : B y + 2 ∈ Ici 1 := by
    change 1 ≤ B y + 2
    have := (abs_le.mp (hb y)).1
    linarith
  have hh : dist (Real.log (B x + 2)) (Real.log (B y + 2)) ≤ dist (B x) (B y) := by
    simpa only [NNReal.coe_one, one_mul, dist_add_right] using
      log_lipschitzOn.dist_le_mul _ hx _ hy
  exact hh.trans (hB.dist_le_mul x y)

theorem unitMultiplier_exists {g : Geometry} {j : ℕ} (B : Config j → ℝ)
    (hp : periodicReal g j B) (hs : symmetricReal j B)
    (hl : ∃ K : ℝ≥0, LipschitzWith K B) (hb : ∀ X, |B X| ≤ 1) :
    ∃ A : Jet g j →L[ℂ] Jet g j,
      (∀ u : Jet g j, ∀ᵐ X ∂configLaw g j, (A u).1 X = (B X : ℂ) * u.1 X) ∧
      ∀ r O b (u : Jet g j), u ∈ formDomain g r j O b →
        A u ∈ formDomain g r j O b := by
  let G : Config j → ℝ := fun X => Real.log (B X + 2)
  have hpos (X : Config j) : 0 < B X + 2 := by
    have := (abs_le.mp (hb X)).1
    linarith
  have hG : multiplierValid g j G := by
    refine ⟨?_, ?_, ?_, 2, ?_⟩
    · cases g with
      | container U => trivial
      | torus L =>
        intro z X
        have he : B (fun i c => X i c + L.val * (z i c : ℝ)) = B X :=
          Complex.ofReal_injective (hp z X)
        simp only [G, he]
    · intro π X
      simp only [G, hs π X]
    · obtain ⟨K, hK⟩ := hl
      exact ⟨K, log_shift_lipschitz hK hb⟩
    · intro X
      have hlo : 1 ≤ B X + 2 := by have := (abs_le.mp (hb X)).1; linarith
      change |Real.log (B X + 2)| ≤ 2
      rw [abs_of_nonneg (Real.log_nonneg hlo)]
      have := Real.log_le_sub_one_of_pos (hpos X)
      have := (abs_le.mp (hb X)).2
      linarith
  let A : Jet g j →L[ℂ] Jet g j :=
    SFLean.Full.W.THW076.expOnJet hG - (2 : ℂ) • ContinuousLinearMap.id ℂ (Jet g j)
  refine ⟨A, ?_, ?_⟩
  · intro u
    change ∀ᵐ X ∂configLaw g j,
      (SFLean.Full.W.THW076.expOnScalar hG u.1 - (2 : ℂ) • u.1) X = _
    filter_upwards [SFLean.Full.W.THW076.expOnScalar_coe hG u.1,
      Lp.coeFn_sub (SFLean.Full.W.THW076.expOnScalar hG u.1) ((2 : ℂ) • u.1),
      Lp.coeFn_smul (2 : ℂ) u.1] with X he hsub hsmul
    rw [hsub, Pi.sub_apply, he, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul, G, Real.exp_log (hpos X), Complex.ofReal_add,
      Complex.ofReal_ofNat]
    ring
  · intro r O b u hu
    exact (SFLean.Full.W.THW019.formSubmodule g r j O b).sub_mem
      (SFLean.Full.W.ACAL40.expOnJet_mem_formDomain hG hu)
      ((SFLean.Full.W.THW019.formSubmodule g r j O b).smul_mem (2 : ℂ) hu)

end SFLean.Full.W.RESID11

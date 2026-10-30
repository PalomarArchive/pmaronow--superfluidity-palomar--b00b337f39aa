module

public import SFLean.Full.Contrib.AFC.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC08
open SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem mesh_count_bound (s : Spatial) (hs : spatialRanges s) (q : Parameters)
    (ha : alphaWindow s q) (hD : 1 ≤ density q) (ht : 0 < q.t) :
    (meshCount q : ℝ) ≤ 2*(q.t+1)*density q^2 := by
  have hDp : 0 < density q := by linarith
  have hα : 1 ≤ q.alpha := by have := hs.1; have := ha.1; linarith
  have hαp : 0 < q.alpha := by linarith
  have hr : 0 < radius q := div_pos hαp hDp
  have heq : q.t / radius q^2 = q.t*density q^2/q.alpha^2 := by
    unfold radius
    field_simp
  have hαsq : 1 ≤ q.alpha^2 := by nlinarith
  have hfrac : q.t / radius q^2 ≤ q.t*density q^2 := by
    rw [heq]
    exact div_le_self (by positivity) hαsq
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ q.t / radius q^2)
  have hDsq : 1 ≤ density q^2 := by nlinarith
  simp only [meshCount, halfMesh, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

theorem exponential_payment (b a : ℝ) (hb : 0 < b) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → 0 < D →
      D^2*Real.exp (-b*D^(1/6 : ℝ)) ≤ D^(-a) := by
  have hl : Tendsto (fun D : ℝ => D^(a+2)*Real.exp (-b*D^(1/6 : ℝ)))
      atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (6*(a+2)) b hb).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6))
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hD]
    congr 2
    ring
  obtain ⟨D0, hD0⟩ := eventually_atTop.1 ((tendsto_order.1 hl).2 1 (by norm_num))
  refine ⟨D0, ?_⟩
  intro D hDD hD
  rw [Real.rpow_neg hD.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hD a)).mpr
  have hp : D^(a+2) = D^a*D^2 := by
    rw [Real.rpow_add hD, Real.rpow_two]
  have h := (hD0 D hDD).le
  rw [hp] at h
  nlinarith

end SFLean.Full.W.AFC08

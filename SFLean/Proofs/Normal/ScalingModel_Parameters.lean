module

public import SFLean.Proofs.Normal.ScalingModel_Cube
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! Parameter family and eventual stiffness in the N14b model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace SFLean.Normal.ScalingModel

def proxy (N : ℕ) (L β : ℝ) : ℝ := β * (N : ℝ) / L ^ 2

def amplitude (N : ℕ) (L β : ℝ) : ℕ := ⌊Real.sqrt (proxy N L β)⌋₊

def gas : TorusGas where
  Ω := Cube
  adm := fun _ _ _ => True
  Z := fun _ _ _ _ => 1
  μ := fun _ _ _ _ => law
  W := fun N L _ β => wind (amplitude N L β)
  fs := fun N L _ T => T * L ^ 2 / (2 * N) * (amplitude N L T⁻¹ : ℝ) ^ 2
  Loop := fun _ _ _ => Unit
  loopWind := fun _ _ _ _ => 0
  bridge := fun _ _ _ => 0
  cycles := fun _ _ _ _ _ => 0

theorem basic : BasicStatement gas := by
  refine ⟨fun _ _ _ _ _ => ⟨by norm_num [gas], law_probability⟩, ?_⟩
  intro L a β _ _ _
  exact ⟨trivial, rfl⟩

theorem amplitude_sq_le (N : ℕ) (L β : ℝ) (hL : 0 < L) (hβ : 0 < β) :
    (amplitude N L β : ℝ) ^ 2 ≤ proxy N L β := by
  have hq : 0 ≤ proxy N L β :=
    div_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg N)) (sq_pos_of_pos hL).le
  have hf := Nat.floor_le (Real.sqrt_nonneg (proxy N L β))
  have hm : 0 ≤ (amplitude N L β : ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hq
  unfold amplitude at hm ⊢
  nlinarith

theorem mgf : Thm310MGFStatement gas := by
  intro N L a β hstd
  letI := law_probability
  have hβ := hstd.2.2.2.1
  refine ⟨?_, fun t => ?_⟩
  · change Measurable (wind (amplitude N L β))
    exact measurable_of_countable _
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (dot t (wind (amplitude N L β) ω))) ∂law) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun _ => (Real.exp_pos _).le), mgf_wind]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∏ i : Fin 3, Real.cosh ((amplitude N L β : ℝ) * t i)) ≤
        ∏ i : Fin 3, Real.exp (((amplitude N L β : ℝ) * t i) ^ 2 / 2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = Real.exp ((amplitude N L β : ℝ) ^ 2 * sqNorm t / 2) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [sqNorm, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ Real.exp (β * N * sqNorm t / L ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hq : 0 ≤ proxy N L β := by unfold proxy; positivity
      have ht : 0 ≤ sqNorm t := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hm := amplitude_sq_le N L β hstd.2.1 hβ
      have hp := mul_le_mul_of_nonneg_right hm ht
      change (amplitude N L β : ℝ) ^ 2 * sqNorm t / 2 ≤ _
      have he : β * N * sqNorm t / L ^ 2 = proxy N L β * sqNorm t := by
        unfold proxy
        ring
      rw [he]
      nlinarith [mul_nonneg hq ht, sq_nonneg (amplitude N L β : ℝ)]

theorem sym : Thm310SymStatement gas := by
  intro N L a β _ σ s
  exact symmetric_wind (amplitude N L β) σ s

theorem pc : PCStatement gas := by
  intro N L a β _
  change β⁻¹ * L ^ 2 / (2 * N) * (amplitude N L (β⁻¹)⁻¹ : ℝ) ^ 2 =
    β⁻¹ * L ^ 2 / (2 * N) * variance (fun ω => (wind (amplitude N L β) ω 0 : ℝ)) law
  rw [inv_inv, variance_wind]

theorem response_lower (N : ℕ) (L T : ℝ) (hL : 0 < L) (hT : 0 < T)
    (hq : 1 ≤ proxy N L T⁻¹) : 1 / 8 ≤ gas.fs N L 1 T := by
  have hq0 : 0 ≤ proxy N L T⁻¹ := by linarith
  have hs : 1 ≤ Real.sqrt (proxy N L T⁻¹) := by
    exact (Real.le_sqrt (by norm_num) hq0).mpr (by simpa using hq)
  have hf := (Nat.div_two_lt_floor hs).le
  have hfsq : proxy N L T⁻¹ / 4 ≤ (amplitude N L T⁻¹ : ℝ) ^ 2 := by
    have hm : 0 ≤ (amplitude N L T⁻¹ : ℝ) := Nat.cast_nonneg _
    have hssq := Real.sq_sqrt hq0
    change Real.sqrt (proxy N L T⁻¹) / 2 ≤ (amplitude N L T⁻¹ : ℝ) at hf
    nlinarith [Real.sqrt_nonneg (proxy N L T⁻¹)]
  have hN : 0 < (N : ℝ) := by
    by_contra hn
    have hz : (N : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
    norm_num [proxy, hz] at hq
  have hc : 0 ≤ T * L ^ 2 / (2 * N) := by positivity
  have hp := mul_le_mul_of_nonneg_left hfsq hc
  have he : T * L ^ 2 / (2 * N) * (proxy N L T⁻¹ / 4) = 1 / 8 := by
    unfold proxy
    field_simp
    <;> ring
  change 1 / 8 ≤ T * L ^ 2 / (2 * N) * (amplitude N L T⁻¹ : ℝ) ^ 2
  rwa [he] at hp

theorem theorem11 : Thm11Statement gas 1 (1 / 8) (1 / 16) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a ρ ha hρ hd T hT _ N L hL hρL δ hδ
  have hprod : Tendsto (fun k => (T⁻¹ * rhoL (N k) (L k)) * L k) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop (mul_pos (inv_pos.mpr hT) hρ) (hρL.const_mul _) hL
  have he : (fun k => (T⁻¹ * rhoL (N k) (L k)) * L k) =ᶠ[atTop]
      (fun k => proxy (N k) (L k) T⁻¹) := by
    filter_upwards [hL.eventually_gt_atTop 0] with k hk
    unfold rhoL proxy
    field_simp
    <;> ring
  have hq := hprod.congr' he
  filter_upwards [hL.eventually_gt_atTop 0, hq.eventually_ge_atTop 1] with k hk hqk
  refine ⟨trivial, ?_⟩
  have hr := response_lower (N k) (L k) T hk hT hqk
  have hpow := Real.rpow_le_one (mul_nonneg hρ.le (pow_nonneg ha.le _)) hd
    (show (0 : ℝ) ≤ 3 / 8 by norm_num)
  change (1 / 8 : ℝ) * (ρ * a ^ 3) ^ (3 / 8 : ℝ) - δ ≤
    T * L k ^ 2 / (2 * N k) * (amplitude (N k) (L k) T⁻¹ : ℝ) ^ 2
  change 1 / 8 ≤ T * L k ^ 2 / (2 * N k) * (amplitude (N k) (L k) T⁻¹ : ℝ) ^ 2 at hr
  linarith

end SFLean.Normal.ScalingModel

module

public import SFLean.W.AFC.Basic
public import Mathlib.Probability.Independence.Integration

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AFC06
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem word_abs_le_sum {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    |∏ a, x a| ≤ ∑ a, |x a|^n := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ (fun a => |x a|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  calc
    |∏ a, x a| = ∏ a, |x a| := Finset.abs_prod _ _
    _ ≤ ∏ _a : Fin n, |x a| :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax
    _ = |x a|^n := by simp
    _ ≤ ∑ a, |x a|^n :=
      Finset.single_le_sum (fun b _ => pow_nonneg (abs_nonneg (x b)) n) ha

theorem centered_power_control {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (_h1 : Integrable X μ) (p : ℕ)
    (hi : Integrable (fun z => |X z|^p) μ) {A B : ℝ} (hA : 0 ≤ A)
    (hm : (∫ z, |X z| ∂μ) ≤ A) (hb : (∫ z, |X z|^p ∂μ) ≤ B) :
    Integrable (fun z => |X z - ∫ w, X w ∂μ|^p) μ ∧
    (∫ z, |X z - ∫ w, X w ∂μ|^p ∂μ) ≤ 2^(p-1)*(B+A^p) := by
  have hmean : |∫ w, X w ∂μ| ≤ A := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm X).trans hm
  have hpoint (z : Ω) : |X z - ∫ w, X w ∂μ|^p ≤
      2^(p-1)*(|X z|^p+A^p) := by
    calc
      _ ≤ (|X z|+A)^p := pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub (X z) (∫ w, X w ∂μ)).trans (add_le_add le_rfl hmean)) p
      _ ≤ _ := add_pow_le (abs_nonneg _) hA p
  have hdom : Integrable (fun z => 2^(p-1)*(|X z|^p+A^p)) μ :=
    (hi.add (integrable_const _)).const_mul _
  have hc : Integrable (fun z => |X z - ∫ w, X w ∂μ|^p) μ := by
    apply hdom.mono' (by fun_prop)
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using hpoint z
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∫ z, 2^(p-1)*(|X z|^p+A^p) ∂μ := integral_mono hc hdom hpoint
    _ = 2^(p-1)*((∫ z, |X z|^p ∂μ)+A^p) := by
      rw [integral_const_mul, integral_add hi (integrable_const _)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity)

theorem product_control {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hm : ∀ a, Measurable (X a)) (hi : ∀ a, Integrable (fun z => |X a z|^n) μ)
    {B : ℝ} (hb : ∀ a, (∫ z, |X a z|^n ∂μ) ≤ B) :
    Integrable (fun z => ∏ a, X a z) μ ∧
    |∫ z, ∏ a, X a z ∂μ| ≤ n*B := by
  have hsum := integrable_finsetSum Finset.univ (fun a _ => hi a)
  have hprod : Integrable (fun z => ∏ a, X a z) μ := by
    apply hsum.mono' ((Finset.measurable_prod _ (fun a _ => hm a)).aestronglyMeasurable)
    filter_upwards [] with z
    exact word_abs_le_sum hn (fun a => X a z)
  refine ⟨hprod, ?_⟩
  calc
    _ ≤ ∫ z, |∏ a, X a z| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => ∏ a, X a z)
    _ ≤ ∫ z, ∑ a, |X a z|^n ∂μ := integral_mono hprod.norm hsum
      (fun z => word_abs_le_sum hn (fun a => X a z))
    _ = ∑ a, ∫ z, |X a z|^n ∂μ := integral_finsetSum _ (fun a _ => hi a)
    _ ≤ ∑ _a : Fin n, B := Finset.sum_le_sum (fun a _ => hb a)
    _ = n*B := by simp

@[fun_prop] theorem meshCentered_measurable (q : Parameters) (y : R3)
    (j : Fin (meshCount q)) : Measurable (meshCentered q y j) := by
  unfold meshCentered meshCubic
  exact (((continuous_const.add (AFC.meshOscillation_continuous q j)).pow 3).sub
    continuous_const).measurable

theorem centered_mesh_power (hp : MeshPowerStatement) (p : ℕ) (hp0 : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Spatial) (q : Parameters), scaleRanges s q →
      ∀ y (j : Fin (meshCount q)),
        Integrable (fun z => |meshCentered q y j z|^p) (motion (delta q) y) ∧
        (∫ z, |meshCentered q y j z|^p ∂motion (delta q) y) ≤ C := by
  obtain ⟨A, hA, h1⟩ := hp 1 (by omega)
  obtain ⟨B, hB, hpow⟩ := hp p hp0
  refine ⟨2^(p-1)*(B+A^p), by positivity, ?_⟩
  intro s q hq y j
  let : IsProbabilityMeasure (motion (delta q) y) := AFC.motion_probability _ _
  have hX : Measurable (meshCubic q j) := by
    unfold meshCubic
    exact ((continuous_const.add (AFC.meshOscillation_continuous q j)).pow 3).measurable
  have hi1 : Integrable (meshCubic q j) (motion (delta q) y) := by
    apply (integrable_norm_iff hX.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs, pow_one] using (h1 s q hq y j).1
  exact centered_power_control (motion (delta q) y) (meshCubic q j) hX hi1 p
    (hpow s q hq y j).1 hA.le (by simpa only [pow_one] using (h1 s q hq y j).2)
    (hpow s q hq y j).2

theorem meshWord_grouped (q : Parameters) (y : R3) {k : ℕ}
    (f : Fin (2*k) → Fin (meshCount q)) (z : SinglePath) :
    meshWord q y f z = ∏ j, meshCentered q y j z ^
      (Finset.univ.filter fun a => f a = j).card := by
  classical
  symm
  simpa only [Finset.prod_const, meshWord] using
    Finset.prod_fiberwise' Finset.univ f (fun j => meshCentered q y j z)

theorem meshWord_singleton (hind : MeshIndependenceLeafStatement) (hp : MeshPowerStatement)
    (s : Spatial) (q : Parameters) (hq : scaleRanges s q) (y : R3) {k : ℕ}
    (f : Fin (2*k) → Fin (meshCount q))
    (hsingle : ∃ j, (Finset.univ.filter fun a => f a = j).card = 1) :
    (∫ z, meshWord q y f z ∂motion (delta q) y) = 0 := by
  classical
  let : IsProbabilityMeasure (motion (delta q) y) := AFC.motion_probability _ _
  have hqt : 0 < q.t := lt_of_le_of_lt
    (inv_nonneg.mpr (SFLean.Full.Fix2.THM2.density_nonneg q)) hq.1
  have hcen : iIndepFun (meshCentered q y) (motion (delta q) y) :=
    (hind q hqt y).comp
      (fun j (x : ℝ) => (1+x)^3 - ∫ w, meshCubic q j w ∂motion (delta q) y)
      (fun _ => by fun_prop)
  let c (j : Fin (meshCount q)) : ℕ := (Finset.univ.filter fun a => f a = j).card
  have hi (j : Fin (meshCount q)) :
      Integrable (fun z => meshCentered q y j z ^ c j) (motion (delta q) y) := by
    by_cases hj : c j = 0
    · simp only [hj, pow_zero]
      exact integrable_const 1
    obtain ⟨_, _, hmom⟩ := centered_mesh_power hp (c j) (Nat.pos_of_ne_zero hj)
    apply (integrable_norm_iff
      ((meshCentered_measurable q y j).pow_const _).aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs, abs_pow] using (hmom s q hq y j).1
  have hpow := hcen.comp (fun j (x : ℝ) => x ^ c j) (fun _ => by fun_prop)
  have hfactor := hpow.integral_fun_prod_eq_prod_integral
    (fun j => (hi j).aestronglyMeasurable)
  simp only [Function.comp_apply] at hfactor
  simp_rw [meshWord_grouped]
  rw [hfactor]
  obtain ⟨j, hj⟩ := hsingle
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  change (∫ z, meshCentered q y j z ^ c j ∂motion (delta q) y) = 0
  simp_rw [show c j = 1 from hj, pow_one]
  obtain ⟨_, _, hmom⟩ := hp 1 (by omega)
  have hX : Measurable (meshCubic q j) := by
    unfold meshCubic
    exact ((continuous_const.add (AFC.meshOscillation_continuous q j)).pow 3).measurable
  have hraw : Integrable (meshCubic q j) (motion (delta q) y) := by
    apply (integrable_norm_iff hX.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs, pow_one] using (hmom s q hq y j).1
  unfold meshCentered
  rw [integral_sub hraw (integrable_const _)]
  simp

theorem CenteredWordStatement_holds : SFLean.Full.Contrib.AFC.CenteredWordStatement := by
  intro hind hp k hk
  have hn : 0 < 2*k := by omega
  obtain ⟨C, hC, hmom⟩ := centered_mesh_power hp (2*k) hn
  refine ⟨((2*k : ℕ) : ℝ)*C, mul_pos (by exact_mod_cast hn) hC, ?_⟩
  intro s q hq y f
  obtain ⟨hi, hb⟩ := product_control (motion (delta q) y) hn
    (fun a => meshCentered q y (f a)) (fun a => meshCentered_measurable q y (f a))
    (fun a => (hmom s q hq y (f a)).1) (fun a => (hmom s q hq y (f a)).2)
  exact ⟨hi, hb, meshWord_singleton hind hp s q hq y f⟩

end SFLean.Full.W.AFC06

module

public import SFLean.Full.Fix2.SAND.Dirichlet
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Topology ENNReal

namespace SFLean.Full.W.F2SAN002

open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND

theorem lp_power_formula {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (q : Y → ℂ)
    (hA : ∀ f, ∀ᵐ y ∂μ, A f y = q y * f y) (n : ℕ) :
    ∀ f, ∀ᵐ y ∂μ, ((A ^ n) f) y = q y ^ n * f y := by
  induction n with
  | zero =>
    intro f
    exact .of_forall fun y => by simp
  | succ n ih =>
    intro f
    filter_upwards [hA ((A ^ n) f), ih f] with y ha hp
    rw [pow_succ']
    change A ((A ^ n) f) y = _
    rw [ha, hp, pow_succ']
    ring

theorem lp_exponential_formula {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (q : Y → ℂ)
    (hA : ∀ f, ∀ᵐ y ∂μ, A f y = q y * f y) (f : Lp ℂ 2 μ) :
    ∀ᵐ y ∂μ, NormedSpace.exp A f y = Complex.exp (q y) * f y := by
  let E : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →L[ℂ] Lp ℂ 2 μ :=
    ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f
  let v : ℕ → Lp ℂ 2 μ := fun n => E ((n.factorial⁻¹ : ℂ) • A ^ n)
  have hs : HasSum v (E (NormedSpace.exp A)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map E E.continuous
  have hn : Summable (fun n => ‖v n‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg (v n))
      (fun n => E.le_opNorm ((n.factorial⁻¹ : ℂ) • A ^ n))
    exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A).mul_left ‖E‖
  have hv (n : ℕ) : ∀ᵐ y ∂μ,
      v n y = (n.factorial⁻¹ : ℂ) * q y ^ n * f y := by
    filter_upwards [Lp.coeFn_smul (n.factorial⁻¹ : ℂ) ((A ^ n) f),
      lp_power_formula A q hA n f] with y hs hp
    change ((n.factorial⁻¹ : ℂ) • ((A ^ n) f)) y = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, hp]
    ring
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hn),
    ae_all_iff.mpr hv] with y hy hvy
  rw [hs.tsum_eq] at hy
  change HasSum (fun n => v n y) (NormedSpace.exp A f y) at hy
  have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (q y)).mul_right (f y)
  have hh : HasSum (fun n => v n y) (Complex.exp (q y) * f y) := by
    simpa only [hvy, smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using he
  exact hy.unique hh

theorem sectorExponentialFormula {X : Type} [MeasurableSpace X] {N C d : ℕ}
    (B : ColorGeometry X N C) (D : SectorData (d := d) B)
    (A : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ)
    (hA : SectorLogMultiplier B D A) : SectorExponentialFormula B A := by
  intro σ t f
  have ht : ∀ g : SectorSpace B σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (((t : ℂ) • A σ) g) x =
        ((t : ℂ) * (totalColorLog B x : ℂ)) * g x := by
    intro g
    filter_upwards [Lp.coeFn_smul (t : ℂ) (A σ g), (hA σ).2 g] with x hs ha
    change ((t : ℂ) • (A σ g)) x = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, ha]
    ring
  filter_upwards [lp_exponential_formula ((t : ℂ) • A σ)
    (fun x => (t : ℂ) * (totalColorLog B x : ℂ)) ht f] with x hx
  simpa only [multiplier, ← Complex.ofReal_mul, Complex.ofReal_exp] using hx

end SFLean.Full.W.F2SAN002

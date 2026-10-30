module

public import SFLean.Full.Challenge.V2.NormalDefinitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

/-! Restriction and zero extension preserve the physical L2 norm. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SFLean.Full.Challenge.V2.L2Correspondence

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (U : Set α)
  (hU : MeasurableSet U)

def zeroExtension (f : Lp ℂ 2 (μ.restrict U)) : Lp ℂ 2 μ :=
  ((memLp_indicator_iff_restrict hU).mpr (Lp.memLp f)).toLp (U.indicator f)

def restriction (f : Lp ℂ 2 μ) : Lp ℂ 2 (μ.restrict U) :=
  ((Lp.memLp f).restrict U).toLp f

theorem zeroExtension_coe (f : Lp ℂ 2 (μ.restrict U)) :
    zeroExtension μ U hU f =ᵐ[μ] U.indicator f := MemLp.coeFn_toLp _

theorem restriction_coe (f : Lp ℂ 2 μ) :
    restriction μ U f =ᵐ[μ.restrict U] f := MemLp.coeFn_toLp _

theorem zeroExtension_norm (f : Lp ℂ 2 (μ.restrict U)) :
    ‖zeroExtension μ U hU f‖ = ‖f‖ := by
  rw [zeroExtension, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU, Lp.norm_def]

theorem restriction_zeroExtension (f : Lp ℂ 2 (μ.restrict U)) :
    restriction μ U (zeroExtension μ U hU f) = f := by
  apply Lp.ext
  exact (restriction_coe μ U _).trans
    (((zeroExtension_coe μ U hU f).filter_mono (ae_mono Measure.restrict_le_self)).trans
      (indicator_ae_eq_restrict hU))

theorem zeroExtension_supported (f : Lp ℂ 2 (μ.restrict U)) :
    ∀ᵐ x ∂μ, x ∉ U → zeroExtension μ U hU f x = 0 := by
  filter_upwards [zeroExtension_coe μ U hU f] with x hx hnot
  rw [hx, indicator_of_notMem hnot]

theorem zeroExtension_restriction (f : Lp ℂ 2 μ)
    (hf : ∀ᵐ x ∂μ, x ∉ U → f x = 0) :
    zeroExtension μ U hU (restriction μ U f) = f := by
  apply Lp.ext
  apply (zeroExtension_coe μ U hU _).trans
  have hrestrict : ∀ᵐ x ∂μ, x ∈ U → restriction μ U f x = f x :=
    (ae_restrict_iff' hU).mp (restriction_coe μ U f)
  filter_upwards [hrestrict, hf] with x hx hzero
  by_cases hmem : x ∈ U
  · rw [indicator_of_mem hmem, hx hmem]
  · rw [indicator_of_notMem hmem, hzero hmem]

theorem zeroExtension_add (f g : Lp ℂ 2 (μ.restrict U)) :
    zeroExtension μ U hU (f + g) = zeroExtension μ U hU f + zeroExtension μ U hU g := by
  apply Lp.ext
  have hadd : ∀ᵐ x ∂μ, x ∈ U → (f + g) x = f x + g x :=
    (ae_restrict_iff' hU).mp (Lp.coeFn_add f g)
  filter_upwards [zeroExtension_coe μ U hU (f + g), zeroExtension_coe μ U hU f,
    zeroExtension_coe μ U hU g, Lp.coeFn_add (zeroExtension μ U hU f)
      (zeroExtension μ U hU g), hadd] with x hsum hf hg hr hs
  rw [hsum, hr, Pi.add_apply, hf, hg]
  by_cases hmem : x ∈ U
  · simp only [indicator_of_mem hmem, hs hmem]
  · simp only [indicator_of_notMem hmem, add_zero]

theorem zeroExtension_smul (c : ℂ) (f : Lp ℂ 2 (μ.restrict U)) :
    zeroExtension μ U hU (c • f) = c • zeroExtension μ U hU f := by
  apply Lp.ext
  have hsmul : ∀ᵐ x ∂μ, x ∈ U → (c • f) x = c • f x :=
    (ae_restrict_iff' hU).mp (Lp.coeFn_smul c f)
  filter_upwards [zeroExtension_coe μ U hU (c • f), zeroExtension_coe μ U hU f,
    Lp.coeFn_smul c (zeroExtension μ U hU f), hsmul] with x hc hf hr hs
  rw [hc, hr, Pi.smul_apply, hf]
  by_cases hmem : x ∈ U
  · simp only [indicator_of_mem hmem, hs hmem]
  · simp only [indicator_of_notMem hmem, smul_zero]

/-- This linear isometry has exactly the functions vanishing off U as its range. -/
def zeroExtensionIsometry : Lp ℂ 2 (μ.restrict U) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := zeroExtension μ U hU
  map_add' := zeroExtension_add μ U hU
  map_smul' := zeroExtension_smul μ U hU
  norm_map' := zeroExtension_norm μ U hU

theorem range_iff (f : Lp ℂ 2 μ) :
    f ∈ Set.range (zeroExtensionIsometry μ U hU) ↔ ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact zeroExtension_supported μ U hU g
  · intro hf
    exact ⟨restriction μ U f, zeroExtension_restriction μ U hU f hf⟩

/-- Zero extension intertwines a measure-preserving relabeling that preserves U. -/
theorem invariance_iff (σ : α → α) (hσ : MeasurePreserving σ μ μ)
    (hσU : ∀ x, σ x ∈ U ↔ x ∈ U) (f : Lp ℂ 2 (μ.restrict U)) :
    (∀ᵐ x ∂μ, zeroExtension μ U hU f (σ x) = zeroExtension μ U hU f x) ↔
      ∀ᵐ x ∂μ.restrict U, f (σ x) = f x := by
  have he := zeroExtension_coe μ U hU f
  have heσ := hσ.quasiMeasurePreserving.ae he
  constructor
  · intro h
    apply (ae_restrict_iff' hU).mpr
    filter_upwards [h, he, heσ] with x hx hx0 hxσ hmem
    rw [hx0, hxσ, indicator_of_mem hmem, indicator_of_mem ((hσU x).mpr hmem)] at hx
    exact hx
  · intro h
    have h' := (ae_restrict_iff' hU).mp h
    filter_upwards [h', he, heσ] with x hx hx0 hxσ
    rw [hx0, hxσ]
    by_cases hmem : x ∈ U
    · rw [indicator_of_mem hmem, indicator_of_mem ((hσU x).mpr hmem)]
      exact hx hmem
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (fun hs => hmem ((hσU x).mp hs))]

end SFLean.Full.Challenge.V2.L2Correspondence

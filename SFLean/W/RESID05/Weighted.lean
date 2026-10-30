module

public import SFLean.Full.Contrib.RESID05.Columns
public import SFLean.W.RESID05.Mass

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID05

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID05

theorem bounded_exp_memLp_top {g : Geometry} {j : ℕ} {F : Config j → ℝ}
    (hF : Measurable F) (hb : ∃ M : ℝ, ∀ X, |F X| ≤ M) :
    MemLp (fun X => (Real.exp (F X) : ℂ)) ⊤ (configLaw g j) := by
  obtain ⟨M, hM⟩ := hb
  apply memLp_top_of_bound hF.exp.complex_ofReal.aestronglyMeasurable (Real.exp M)
  exact ae_of_all _ (fun X => by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hM X)))

theorem bounded_exp_double {j : ℕ} {F : Config j → ℝ}
    (hb : ∃ M : ℝ, ∀ X, |F X| ≤ M) :
    ∃ C : ℝ, ∀ X, |Real.exp (2 * F X)| ≤ C := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨Real.exp (2 * M), fun X => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hM X)) (by norm_num))

theorem normalizedKernel_stronglyMeasurable
    (p : Parameters) (d : ThermalData p.geometry) (F : Config p.N → ℝ)
    (hF : Measurable F) (hpos : 0 < tiltMoment p d F) :
    StronglyMeasurable (normalizedKernel p d F hpos) :=
  (((hF.exp.complex_ofReal.comp measurable_fst).mul
    ((ACAL37.halfKernel_measurable _).comp measurable_swap)).div_const _).stronglyMeasurable

theorem normalizedColumn_memLp (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖))
    (F : Config p.N → ℝ) (hF : Measurable F)
    (hb : ∃ M : ℝ, ∀ X, |F X| ≤ M) (hpos : 0 < tiltMoment p d F) :
    MemLp (normalizedColumn p d F hpos) 2 (configLaw p.geometry p.N) := by
  have hc : MemLp (fun Z => (Real.exp (F Z) : ℂ) /
      (Real.sqrt (tiltMoment p d F) : ℂ)) ⊤ (configLaw p.geometry p.N) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (bounded_exp_memLp_top (g := p.geometry) hF hb).const_mul
        (Real.sqrt (tiltMoment p d F) : ℂ)⁻¹
  exact hc.smul (rootColumn_memLp (ACAL37.gibbs_zero_valid p d hd).2.1 hs)

theorem normalizedColumn_ae_mem_formDomain
    (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖)) (F : Config p.N → ℝ)
    (hpos : 0 < tiltMoment p d F) :
    ∀ᵐ Z ∂configLaw p.geometry p.N,
      normalizedColumn p d F hpos Z ∈ formDomain p.geometry (radius p) p.N univ true := by
  filter_upwards [rootColumn_ae_mem_formDomain (ACAL37.gibbs_zero_valid p d hd).2.1 hs]
    with Z hZ
  exact (SFLean.Full.W.THW019.formSubmodule _ _ _ _ _).smul_mem _ hZ

theorem normalizedColumn_mass (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖))
    (F : Config p.N → ℝ) (hF : Measurable F)
    (hb : ∃ M : ℝ, ∀ X, |F X| ≤ M) (hpos : 0 < tiltMoment p d F) :
    (∫ Z, ‖(normalizedColumn p d F hpos Z).1‖ ^ 2 ∂configLaw p.geometry p.N) = 1 := by
  let M := tiltMoment p d F
  have hpoint (Z : Config p.N) : ‖(normalizedColumn p d F hpos Z).1‖ ^ 2 =
      (Real.exp (2 * F Z) *
        ‖(rootColumn (gibbs p d p.N (fun _ => 0)) Z).1‖ ^ 2) / M := by
    simp only [normalizedColumn, Prod.smul_fst, norm_smul, norm_div, mul_pow, div_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hpos.le,
      ← Real.exp_nat_mul, Nat.cast_ofNat]
    ring
  simp_rw [hpoint]
  rw [integral_div, rootColumn_weighted_mass (ACAL37.gibbs_zero_valid p d hd).2.1 hs
    (fun Z => Real.exp (2 * F Z)) ((measurable_const.mul hF).exp) (bounded_exp_double hb)]
  change M / M = 1
  exact div_self hpos.ne'

theorem normalizedColumn_scalar_ae (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖)) (F : Config p.N → ℝ)
    (hpos : 0 < tiltMoment p d F) :
    ∀ᵐ Z ∂configLaw p.geometry p.N,
      (normalizedColumn p d F hpos Z).1 =ᵐ[configLaw p.geometry p.N]
        fun X => normalizedKernel p d F hpos (Z, X) := by
  filter_upwards [rootColumn_scalar_ae (ACAL37.gibbs_zero_valid p d hd).2.1 hs] with Z hZ
  filter_upwards [hZ, Lp.coeFn_smul
    ((Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ))
    (rootColumn (gibbs p d p.N (fun _ => 0)) Z).1] with X hX hsmul
  change (((Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ)) •
    (rootColumn (gibbs p d p.N (fun _ => 0)) Z).1) X = _
  rw [hsmul]
  change _ * _ = _
  rw [hX]
  dsimp only [normalizedKernel]
  ring

theorem HalfKernelColumnsStatementV3_of_summability (hs : GibbsRootJetSummabilityStatement) :
    HalfKernelColumnsStatementV3 := by
  intro p d hp hd _ F hF _ _ hb _ hpos
  have hsum := hs p d hp hd
  exact ⟨normalizedColumn p d F hpos, normalizedColumn_memLp p d hd hsum F hF hb hpos,
    normalizedKernel_stronglyMeasurable p d F hF hpos,
    normalizedColumn_ae_mem_formDomain p d hd hsum F hpos,
    normalizedColumn_mass p d hd hsum F hF hb hpos,
    normalizedColumn_scalar_ae p d hd hsum F hpos⟩

end SFLean.Full.W.RESID05

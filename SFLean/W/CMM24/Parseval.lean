module

public import SFLean.Full.Contrib.CMM24.HalfKernel
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval
public import SFLean.W.SDX039.InvariantHeatRestriction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM24

open SFLean.Full.Contrib.CMM
open SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (Start)

theorem basis_parseval {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis I ℂ H) (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖inner ℂ v (e j)‖ ^ 2) := by
  have h : HasSum (fun j => ‖inner ℂ (e j) v‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, HilbertBasis.repr_apply_apply,
      Real.rpow_two, e.repr.norm_map] using
      lp.hasSum_norm (p := 2) (by norm_num) (e.repr v)
  calc
    _ = ∑' j, ENNReal.ofReal (‖inner ℂ (e j) v‖ ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖inner ℂ (e j) v‖)
        h.summable, h.tsum_eq]
    _ = _ := tsum_congr fun j => by rw [norm_inner_symm]

theorem colored_norm_integral (a : Application) (f : Colored a) :
    (∑ σ : Assignment a.q.N (a.nstar + 1),
      ∫⁻ X, ENNReal.ofReal (‖((colorInclusion a) f σ) X‖ ^ 2) ∂sectorLaw a σ) =
        ENNReal.ofReal (‖f‖ ^ 2) := by
  calc
    _ = ∑ σ : Assignment a.q.N (a.nstar + 1),
        ENNReal.ofReal (‖f.val σ‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro σ _
      convert (SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _
        (Lp.memLp ((colorInclusion a) f σ))).trans
        (congrArg (fun g => ENNReal.ofReal (‖g‖ ^ 2))
          (Lp.toLp_coeFn ((colorInclusion a) f σ) _)) using 1 <;> rfl
    _ = _ := by
      change (∑ σ, ENNReal.ofReal (‖f.val σ‖ ^ 2)) = ENNReal.ofReal (‖f.val‖ ^ 2)
      rw [PiLp.norm_sq_eq_of_L2,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem rows_norm_halfSquare (a : Application) (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (u : ℝ) (r : Assignment a.q.N (a.nstar + 1) → Start a.q.N → Colored a)
    (hr : HalfRowsLinked a W u r) :
    (∑ σ, ∫⁻ X, ENNReal.ofReal (‖r σ X‖ ^ 2) ∂sectorLaw a σ) =
      halfSquare a W u := by
  unfold halfSquare
  apply Finset.sum_congr rfl
  intro σ _
  apply lintegral_congr
  intro X
  rw [← colored_norm_integral a (r σ X)]
  apply Finset.sum_congr rfl
  intro τ _
  apply lintegral_congr_ae
  filter_upwards [hr σ X τ] with Y hY
  rw [hY]

theorem rows_spectral_trace (a : Application) {J : Type} [Countable J]
    (L : Hamiltonian (Colored a) J) (hL : HeatRegular L)
    (t : ℝ) (ht : 0 < t)
    (r : Assignment a.q.N (a.nstar + 1) → Start a.q.N → Colored a)
    (hc : ∀ σ j, ∀ᵐ X ∂sectorLaw a σ,
      inner ℂ (r σ X) (L.basis j) =
        (Real.exp (-t * L.energy j) : ℂ) * ((colorInclusion a) (L.basis j) σ) X) :
    (∑ σ, ∫⁻ X, ENNReal.ofReal (‖r σ X‖ ^ 2) ∂sectorLaw a σ) =
      ENNReal.ofReal (heatTrace L (2 * t)) := by
  let w : J → ℂ := fun j => Real.exp (-t * L.energy j)
  let c : J → ℝ≥0∞ := fun j => ENNReal.ofReal (‖w j‖ ^ 2)
  have hσ (σ : Assignment a.q.N (a.nstar + 1)) :
      (∫⁻ X, ENNReal.ofReal (‖r σ X‖ ^ 2) ∂sectorLaw a σ) =
        ∑' j, c j * ∫⁻ X, ENNReal.ofReal
          (‖((colorInclusion a) (L.basis j) σ) X‖ ^ 2) ∂sectorLaw a σ := by
    calc
      _ = ∫⁻ X, ∑' j, ENNReal.ofReal (‖inner ℂ (r σ X) (L.basis j)‖ ^ 2)
          ∂sectorLaw a σ :=
        lintegral_congr fun X => basis_parseval L.basis (r σ X)
      _ = ∫⁻ X, ∑' j, c j * ENNReal.ofReal
          (‖((colorInclusion a) (L.basis j) σ) X‖ ^ 2) ∂sectorLaw a σ := by
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.mpr (hc σ)] with X hX
        apply tsum_congr
        intro j
        rw [hX j, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ∑' j, ∫⁻ X, c j * ENNReal.ofReal
          (‖((colorInclusion a) (L.basis j) σ) X‖ ^ 2) ∂sectorLaw a σ := by
        exact lintegral_tsum fun j => aemeasurable_const.mul
          (((Lp.aestronglyMeasurable ((colorInclusion a) (L.basis j) σ)).norm.pow 2).aemeasurable.ennreal_ofReal)
      _ = _ := tsum_congr fun j =>
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc
    _ = ∑ σ : Assignment a.q.N (a.nstar + 1),
        ∑' j, c j * ∫⁻ X, ENNReal.ofReal
          (‖((colorInclusion a) (L.basis j) σ) X‖ ^ 2) ∂sectorLaw a σ :=
      Finset.sum_congr rfl fun σ _ => hσ σ
    _ = ∑' j, ∑ σ : Assignment a.q.N (a.nstar + 1),
        c j * ∫⁻ X, ENNReal.ofReal
          (‖((colorInclusion a) (L.basis j) σ) X‖ ^ 2) ∂sectorLaw a σ :=
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ = ∑' j, c j := by
      apply tsum_congr
      intro j
      rw [← Finset.mul_sum, colored_norm_integral,
        L.basis.orthonormal.norm_eq_one]
      simp
    _ = ∑' j, ENNReal.ofReal (Real.exp (-(2 * t) * L.energy j)) := by
      apply tsum_congr
      intro j
      dsimp only [c, w]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        pow_two, ← Real.exp_add]
      congr 2
      ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg
      (fun _ => (Real.exp_pos _).le) (hL.2 (2 * t) (by positivity))).symm

theorem rows_heat_trace (a : Application) {J : Type} [Countable J]
    (L : Hamiltonian (Colored a) J) (hL : HeatRegular L)
    (t : ℝ) (ht : 0 < t)
    (r : Assignment a.q.N (a.nstar + 1) → Start a.q.N → Colored a)
    (hact : ∀ f σ, ∀ᵐ X ∂sectorLaw a σ,
      inner ℂ (r σ X) f = ((colorInclusion a) (heat L t f) σ) X) :
    (∑ σ, ∫⁻ X, ENNReal.ofReal (‖r σ X‖ ^ 2) ∂sectorLaw a σ) =
      ENNReal.ofReal (heatTrace L (2 * t)) := by
  apply rows_spectral_trace a L hL t ht r
  intro σ j
  let c : ℂ := Real.exp (-t * L.energy j)
  have he : (colorInclusion a) (heat L t (L.basis j)) σ =
      c • ((colorInclusion a) (L.basis j) σ) := by
    rw [SFLean.Full.W.SDX039.heat_basis L hL t ht j]
    rfl
  filter_upwards [hact (L.basis j) σ,
    Lp.coeFn_smul c ((colorInclusion a) (L.basis j) σ)] with X hX hsmul
  rw [he] at hX
  exact hX.trans hsmul

end SFLean.Full.W.CMM24

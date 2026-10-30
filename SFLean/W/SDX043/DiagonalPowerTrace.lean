module

public import SFLean.Full.Thermal.Sandwich.Trace
public import SFLean.Full.Entropy.Vendor.TraceSpectral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
Diagonal powers and positive power traces for arbitrary Hilbert-basis indices.
The supporting-line argument follows the proof in SFLean/W/ENW008/PowerTrace.lean.
-/

noncomputable section

namespace SFLean.Full.W.SDX043

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A supporting line for a real power on the nonnegative half-line. -/
theorem rpow_support {d t q : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hq : 1 < q) :
    d ^ q + (q * d ^ (q - 1)) * (t - d) ≤ t ^ q := by
  have hd' := Real.hasDerivAt_rpow_const (x := d) (p := q) (Or.inr hq.le)
  rcases lt_trichotomy d t with hdt | rfl | htd
  · have h := (convexOn_rpow hq.le).le_slope_of_hasDerivAt hd ht hdt hd'
    rw [slope_def_field] at h
    have hmul := (le_div_iff₀ (sub_pos.mpr hdt)).mp h
    linarith
  · simp
  · have h := (convexOn_rpow hq.le).slope_le_of_hasDerivAt ht hd htd hd'
    rw [slope_def_field] at h
    have hmul := (div_le_iff₀ (sub_pos.mpr htd)).mp h
    nlinarith

/-- Functional calculus transfers the scalar supporting line to a unit-vector bound. -/
theorem rpow_quadratic_le {T : H →L[ℂ] H} (hT : T.IsPositive)
    {q : ℝ} (hq : 1 < q) (x : H) (hx : ‖x‖ = 1) :
    ((inner ℂ x (T x)).re) ^ q ≤ (inner ℂ x (CFC.rpow T q x)).re := by
  let d : ℝ := (inner ℂ x (T x)).re
  let k : ℝ := q * d ^ (q - 1)
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hsa := hT.isSymmetric.isSelfAdjoint
  have hle : cfc (fun t : ℝ => d ^ q - k * d + k * t) T ≤
      cfc (fun t : ℝ => t ^ q) T := by
    apply cfc_mono (hf := by fun_prop)
      (hg := (Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn)
    intro t ht
    have h := rpow_support (d := d) (t := t) (q := q) (hT.re_inner_nonneg_right x)
      (spectrum_nonneg_of_nonneg hn ht) hq
    convert h using 1
    dsimp only [k]
    ring
  rw [cfc_const_add (d ^ q - k * d) (fun t : ℝ => k * t) T (by fun_prop) hsa,
    cfc_const_mul_id k T hsa, Algebra.algebraMap_eq_smul_one,
    ← CFC.rpow_eq_cfc_real hn] at hle
  have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right x
  simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, inner_add_right, inner_smul_right_eq_smul,
    map_sub, map_add, RCLike.smul_re] at hpos
  change 0 ≤ (inner ℂ x ((CFC.rpow T q) x)).re -
    ((d ^ q - k * d) * (inner ℂ x x).re + k * d) at hpos
  have hxx : (inner ℂ x x).re = 1 := by simp [inner_self_eq_norm_sq_to_K, hx]
  rw [hxx, mul_one] at hpos
  change d ^ q ≤ _
  linarith

/-- The frozen diagonal power-trace bound, including summability. -/
theorem DiagonalPowerTraceStatement_holds (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.DiagonalPowerTraceStatement a := by
  intro T q hT hq hfinite b
  have hpower : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  have ht := SFLean.Full.Entropy.Vendor.QuantumTrace.hasSum_trace_basis a b hpower
    hfinite.hasSum
  have hle (i : I) : (SFLean.Full.Thermal.Sandwich.diagonal b T i) ^ q ≤
      SFLean.Full.Thermal.Sandwich.diagonal b (CFC.rpow T q) i :=
    rpow_quadratic_le hT hq (b i) (b.orthonormal.norm_eq_one i)
  have hsum := Summable.of_nonneg_of_le
    (fun i => Real.rpow_nonneg (hT.re_inner_nonneg_right (b i)) q) hle ht.summable
  refine ⟨hsum, ?_⟩
  exact (hsum.tsum_le_tsum hle ht.summable).trans_eq ht.tsum_eq

end SFLean.Full.W.SDX043

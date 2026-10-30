module

public import SFLean.W.UFK19O.MixedKernel

@[expose] public section

/-! Pointwise kernel bound for the mixed increment. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}
  (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
  (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)

attribute [local irreducible] periodicMass periodicKernel

include hκ hG in
theorem zeroMass_ne_top (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G (fun _ => 0) t x y ≠ ⊤ :=
  HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG (fun _ => 0)
    measurable_const 0 le_rfl (by intro _; simp) t x y

include hκ hG hV hbound in
theorem mixedMass_ne_top (s t : Duration) (x y : Periodic ι L) :
    mixedMass κ G V s t x y ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (zeroMass_ne_top κ hκ G hG _ x y))
    (mixedMass_le_zero κ hκ G hG V hV M hbound s t x y)

include hκ hG hV hM hbound in
theorem mixed_integral_eq (s t : Duration) (x y : Periodic ι L) :
    (∫ z, periodicKernel ι L κ G V s x z * periodicKernel ι L κ G (fun _ => 0) t z y
        ∂periodicLaw ι L) = (((mixedMass κ G V s t x y).toReal : ℝ) : ℂ) := by
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V s x z) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V hV M hbound s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) t z y) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  have hn₁ (a b : Periodic ι L) : periodicMass ι L κ G V s a b ≠ ⊤ :=
    HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM hbound s a b
  unfold mixedMass
  rw [← integral_toReal (μ := periodicLaw ι L)
      (f := fun z => periodicMass ι L κ G V s x z *
        periodicMass ι L κ G (fun _ => 0) t z y) (hs.mul ht).aemeasurable
      (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (hn₁ x z)
        (zeroMass_ne_top κ hκ G hG t z y))),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_mul, Complex.ofReal_mul,
      UFK18S.periodicKernel_eq ι L κ hκ G hG V hV M hM hbound,
      HFKA06.periodicKernel_zero_eq ι L κ hκ G hG]

include hκ hG hV hM hbound in
theorem mixed_kernel_bound (s t : Duration) (x y : Periodic ι L) :
    ‖periodicKernel ι L κ G V (addDuration s t) x y -
        ∫ z, periodicKernel ι L κ G V s x z * periodicKernel ι L κ G (fun _ => 0) t z y
          ∂periodicLaw ι L‖ ≤
      Real.exp (M*s.val) * (Real.exp (M*t.val) - 1) *
        ‖periodicKernel ι L κ G (fun _ => 0) (addDuration s t) x y‖ := by
  have hb := periodicMass_mixed_bounds κ hκ G hG V hV M hbound s t x y
  have hz := mixedMass_le_zero κ hκ G hG V hV M hbound s t x y
  have hfin := HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM hbound
    (addDuration s t) x y
  have hfin₀ := zeroMass_ne_top κ hκ G hG (addDuration s t) x y
  have hmix := mixedMass_ne_top κ hκ G hG V hV M hbound s t x y
  rw [mixed_integral_eq κ hκ G hG V hV M hM hbound,
    UFK18S.periodicKernel_eq ι L κ hκ G hG V hV M hM hbound,
    HFKA06.periodicKernel_zero_eq ι L κ hκ G hG, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  set A := (periodicMass ι L κ G V (addDuration s t) x y).toReal
  set B := (mixedMass κ G V s t x y).toReal
  set C := (periodicMass ι L κ G (fun _ => 0) (addDuration s t) x y).toReal
  set e := Real.exp (M*t.val)
  set es := Real.exp (M*s.val)
  have h1 : A ≤ e * B := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmix) hb.1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  have h2 : B ≤ e * A := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  have h3 : B ≤ es * C := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀) hz
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have he1 : 1 ≤ e := Real.one_le_exp (mul_nonneg hM t.property.le)
  have hAB : |A - B| ≤ (e - 1) * B := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hB (sq_nonneg (e-1))]
    · linarith
  calc
    |A - B| ≤ (e - 1) * B := hAB
    _ ≤ (e - 1) * (es * C) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = es * (e - 1) * C := by ring

end SFLean.Full.W.UFK19O

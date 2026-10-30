module

public import SFLean.W.UFK21S.FreePeriodic
public import SFLean.W.UFK21S.SchurBound
public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK21S

open Contrib.BHYP

theorem periodicKernel_norm_le_free (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    ‖periodicKernel ι L κ G V t x y‖ ≤
      Real.exp (M*t.val) * freePeriodicDensity ι L κ t (x,y) := by
  have hmass := HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM
    hbound t x y
  have hfree := HFKA.FreeLatticeFinitenessStatement_holds ι L κ hκ t
    (WithLp.toLp 2 (periodicRepresentative ι L x))
    (WithLp.toLp 2 (periodicRepresentative ι L y))
  have hb := HFKA.periodicMass_le_free ι L κ hκ G hG V hV M hbound t x y
  rw [periodicKernel, ite_eq_right hmass, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (M*t.val)) * freePeriodicMass ι L κ t (x,y)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfree) hb
    _ = _ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      rfl

theorem periodic_pairing_bound (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (f g : PeriodicL2 ι L)
    (hI : Integrable (kernelPair (periodicLaw ι L) (periodicKernel ι L κ G V t) f g)
      ((periodicLaw ι L).prod (periodicLaw ι L))) :
    ‖∫ z, kernelPair (periodicLaw ι L) (periodicKernel ι L κ G V t) f g z
      ∂((periodicLaw ι L).prod (periodicLaw ι L))‖ ≤ Real.exp (M*t.val) * ‖f‖ * ‖g‖ := by
  let := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hC⟩ := freePeriodicDensity_bounded ι L κ hκ t
  exact schur_pairing_bound (periodicLaw ι L) (freePeriodicDensity ι L κ t)
    (measurable_freePeriodicDensity ι L κ hκ t) (fun _ => ENNReal.toReal_nonneg) C hC
    (freePeriodicDensity_row ι L κ hκ t) (freePeriodicDensity_col ι L κ hκ t)
    (Real.exp (M*t.val)) (Real.exp_nonneg _) (periodicKernel ι L κ G V t)
    (periodicKernel_norm_le_free ι L κ hκ G hG V hV M hM hbound t) f g hI

theorem PeriodicFieldGrowthStatement_holds : Contrib.UFK.PeriodicFieldGrowthStatement := by
  intro ι _ _ L κ hκ G hG hzero V hV M hM hbound P hpair hnonpos t ht f
  by_cases hzt : t = 0
  · subst t
    simp [hnonpos 0 le_rfl]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzt)
    let u := P t f
    have hrep := hpair t htpos f u
    have hkernel := periodic_pairing_bound ι L κ hκ G hG V hV M hM hbound ⟨t, htpos⟩
      (f : PeriodicL2 ι L) (u : PeriodicL2 ι L) hrep.1
    rw [← hrep.2] at hkernel
    change ‖inner ℂ (u : PeriodicL2 ι L) (u : PeriodicL2 ι L)‖ ≤ _ at hkernel
    simp only [inner_self_eq_norm_sq_to_K] at hkernel
    have hkernel' : ‖u‖^2 ≤ (Real.exp (M*t) * ‖f‖) * ‖u‖ := by
      simpa using hkernel
    have hresult : ‖u‖ ≤ Real.exp (M*t) * ‖f‖ := by
      by_cases hu : ‖u‖ = 0
      · rw [hu]
        positivity
      · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hkernel')
          (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))
    exact hresult

end SFLean.Full.W.UFK21S

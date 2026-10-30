module

public import SFLean.Full.Magnetic.FormNodes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX037
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem representative_coordinate_memLp_top (p : Problem) (i : Fin p.N) (c : Fin 3) :
    MemLp (fun X : State p => (Paths.representative p.N p.M X i c : ℂ)) ∞
      (Operators.torusLaw p.N p.M) := by
  have : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have hm : Measurable (fun X : State p => Paths.representative p.N p.M X i c) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco p.M.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    p.M.val
  apply Eventually.of_forall
  intro X
  have hx := (QuotientAddGroup.equivIcoMod p.M.property 0 (X i c)).property
  change 0 ≤ Paths.representative p.N p.M X i c ∧
    Paths.representative p.N p.M X i c < 0 + p.M.val at hx
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.1, zero_add] using hx.2.le

theorem centered_coordinate_memLp_top (p : Problem) (i : Fin p.N) (c : Fin 3) :
    MemLp (fun X : State p => ((Paths.representative p.N p.M X i - p.center) c : ℂ)) ∞
      (Operators.torusLaw p.N p.M) := by
  convert (representative_coordinate_memLp_top p i c).sub
    (memLp_top_const (p.center c : ℂ)) using 1
  ext X
  simp only [PiLp.sub_apply, Pi.sub_apply, Complex.ofReal_sub]

theorem coefficient_memLp_top (p : Problem) (d : Paths.Direction p.N) :
    MemLp (fun X : State p => (coefficient p X d : ℂ)) ∞
      (Operators.torusLaw p.N p.M) := by
  rcases d with ⟨i, c⟩
  have h (a b : Fin 3) :=
    (centered_coordinate_memLp_top p i b).const_mul (p.field a : ℂ)
  fin_cases c
  · convert ((h 1 2).sub (h 2 1)).const_mul (1 / 2 : ℂ) using 1
    ext X
    simp [coefficient, Paths.cross3, cross_apply]
  · convert ((h 2 0).sub (h 0 2)).const_mul (1 / 2 : ℂ) using 1
    ext X
    simp [coefficient, Paths.cross3, cross_apply]
  · convert ((h 0 1).sub (h 1 0)).const_mul (1 / 2 : ℂ) using 1
    ext X
    simp [coefficient, Paths.cross3, cross_apply]

theorem covariant_gradient_memLp (p : Problem) (u : Jet p) (d : Paths.Direction p.N) :
    MemLp (fun X : State p => -Complex.I * Operators.gradient u d X -
      (coefficient p X d : ℂ) * Operators.scalar u X) 2
      (Operators.torusLaw p.N p.M) := by
  exact ((Lp.memLp (Operators.gradient u d)).const_mul (-Complex.I)).sub
    ((coefficient_memLp_top p d).fun_mul (Lp.memLp (Operators.scalar u)))

theorem magneticIntegrand_integrable (p : Problem) (hp : Valid p) (v u : Jet p) :
    Integrable (magneticIntegrand p v u) (Operators.torusLaw p.N p.M) := by
  have hV : MemLp (fun X : State p => (p.potential X : ℂ)) ∞
      (Operators.torusLaw p.N p.M) := by
    apply memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp hp.2.2.2.1).aestronglyMeasurable p.bound
    exact Eventually.of_forall fun X => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
        hp.2.2.2.2.2.1 X
  unfold magneticIntegrand
  apply Integrable.add
  · apply integrable_finsetSum
    intro d _
    exact memLp_one_iff_integrable.mp
      ((covariant_gradient_memLp p v d).star.fun_mul (covariant_gradient_memLp p u d))
  · exact memLp_one_iff_integrable.mp
      ((hV.fun_mul (r := 2) (Lp.memLp (Operators.scalar v)).star).fun_mul
        (Lp.memLp (Operators.scalar u)))

theorem N14IntegrabilityStatement_holds :
    SFLean.Full.Magnetic.N14IntegrabilityStatement := by
  intro p hp v _ u _
  exact magneticIntegrand_integrable p hp v u

end SFLean.Full.W.MGX037

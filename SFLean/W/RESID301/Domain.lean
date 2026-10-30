module

public import SFLean.Full.Contrib.RESID301.Energy
public import SFLean.W.WSFK02.Correlation

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter ContinuousLinearMap
open scoped Topology

namespace SFLean.Full.W.RESID301
open Operators Contrib.RESID301

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]
  {D : Set (FormJet H ι)} {q : FormJet H ι → ℝ}
  {P : ℝ → physicalSpace D →L[ℂ] physicalSpace D} {M : ℝ}

omit [Fintype ι] in
theorem family_commute (hP : FormEnergyFamily D q P M)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : Commute (P t) (P s) := by
  change (P t).comp (P s) = (P s).comp (P t)
  rw [← hP.2.1 t s ht hs, ← hP.2.1 s t hs ht, add_comm t s]

omit [Fintype ι] in
theorem family_defect_positive (hP : FormEnergyFamily D q P M)
    (s : ℝ) (hs : 0 ≤ s) : (WSFK02.shiftedDefect P M s).IsPositive := by
  let : IsClosed (physicalSpace D : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (physicalSpace D) := inferInstance
  apply WSFK02.one_sub_positive
  · exact (show IsSelfAdjoint (Real.exp (-M*s) : ℂ) from Complex.conj_ofReal _).smul
      (hP.2.2.2.1 s hs)
  · intro x
    calc
      ‖(Real.exp (-M*s) : ℂ) • P s x‖ = Real.exp (-M*s) * ‖P s x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-M*s) * (Real.exp (M*s) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hP.2.2.2.2.1 s hs x) (Real.exp_nonneg _)
      _ = ‖x‖ := by rw [← mul_assoc, ← Real.exp_add]; simp

omit [Fintype ι] in
theorem family_domain_preserved (hP : FormEnergyFamily D q P M)
    (t : ℝ) (ht : 0 ≤ t) (g : physicalSpace D)
    (hg : ∃ u ∈ D, scalar u = (g : H)) :
    ∃ u ∈ D, scalar u = (P t g : H) := by
  let : IsClosed (physicalSpace D : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (physicalSpace D) := inferInstance
  obtain ⟨C, hC, hCg⟩ := (hP.2.2.2.2.2.1 g).mpr hg
  apply (hP.2.2.2.2.2.1 (P t g)).mp
  refine ⟨Real.exp (M*t)^2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro s hs hs1
  have hcomm : Commute (P t) (WSFK02.shiftedDefect P M s) :=
    (Commute.one_right _).sub_right (by
      change (P t) * ((Real.exp (-M*s) : ℂ) • P s) =
        ((Real.exp (-M*s) : ℂ) • P s) * P t
      apply ContinuousLinearMap.ext
      intro x
      simp only [mul_apply_eq_comp, smul_apply, map_smul]
      exact congrArg (fun y => (Real.exp (-M*s) : ℂ) • y)
        (congrArg (fun A : physicalSpace D →L[ℂ] physicalSpace D => A x)
          (family_commute hP s t hs.le ht).eq))
  have h := WSFK02.positive_quadratic_bound (P t) (WSFK02.shiftedDefect P M s)
    (Real.exp (M*t)) (hP.2.2.2.1 t ht)
    (family_defect_positive hP s hs.le) hcomm (hP.2.2.2.2.1 t ht) g
  rw [WSFK02.shiftedDefect_pair, WSFK02.shiftedDefect_pair] at h
  apply h.trans
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hCg s hs hs1) (sq_nonneg (Real.exp (M*t)))

end SFLean.Full.W.RESID301

module

public import SFLean.Full.Contrib.RESID313.Energy
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.RESID313

variable {S : Type} [Fintype S] {E : S → Type}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
  [∀ s, CompleteSpace (E s)]

def directSum (T : ∀ s, E s →L[ℂ] E s) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s => (T s).comp (PiLp.proj 2 E s)))

omit [Fintype S] [∀ s, CompleteSpace (E s)] in
theorem directSum_apply (T : ∀ s, E s →L[ℂ] E s) (f : PiLp 2 E) (s : S) :
    directSum T f s = T s (f s) := rfl

theorem defect_nonneg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (b : ℝ) (hb : 0 < b)
    (hT : ∀ f, ‖T f‖ ≤ b * ‖f‖) (f : H) :
    0 ≤ ‖f‖^2 - b⁻¹ * (inner ℂ f (T f)).re := by
  have hi : (inner ℂ f (T f)).re ≤ b * ‖f‖^2 := by
    calc
      _ ≤ ‖inner ℂ f (T f)‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖T f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (b * ‖f‖) := mul_le_mul_of_nonneg_left (hT f) (norm_nonneg _)
      _ = _ := by ring
  have hi' := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hb.le)
  rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at hi'
  exact sub_nonneg.mpr hi'

theorem energy_directSum (D : ∀ s, Set (E s)) (q : ∀ s, E s → ℝ)
    (P : ∀ s, ℝ → E s →L[ℂ] E s) (M : ℝ)
    (hP : ∀ s, EnergyFamily (D s) (q s) (P s) M) :
    EnergyFamily {f : PiLp 2 E | ∀ s, f s ∈ D s}
      (fun f => ∑ s, q s (f s)) (fun t => directSum (fun s => P s t)) M := by
  classical
  have hd (f : PiLp 2 E) (t : ℝ) :
      ‖f‖^2 - Real.exp (-M*t) *
        (inner ℂ f (directSum (fun s => P s t) f)).re =
      ∑ s, (‖f s‖^2 - Real.exp (-M*t) * (inner ℂ (f s) (P s t (f s))).re) := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  have hn (f : PiLp 2 E) (t : ℝ) (ht : 0 ≤ t) (s : S) :
      0 ≤ ‖f s‖^2 - Real.exp (-M*t) * (inner ℂ (f s) (P s t (f s))).re := by
    rw [show -M*t = -(M*t) by ring, Real.exp_neg]
    exact defect_nonneg (P s t) (Real.exp (M*t)) (Real.exp_pos _)
      ((hP s).2.2.2.2.1 t ht) (f s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext f s
    change P s 0 (f s) = f s
    rw [(hP s).1]
    rfl
  · intro u v hu hv
    ext f s
    change P s (u+v) (f s) = P s u (P s v (f s))
    rw [(hP s).2.1 u v hu hv]
    rfl
  · intro f
    exact (PiLp.continuousLinearEquiv 2 ℂ E).symm.continuous.comp
      (continuous_pi (fun s => (hP s).2.2.1 (f s)))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    simp only [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ => ((hP s).2.2.2.1 t ht).isSymmetric (f s) (g s)
  · intro t ht f
    have hsq : ‖directSum (fun s => P s t) f‖^2 ≤ (Real.exp (M*t) * ‖f‖)^2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      change ‖P s t (f s)‖^2 ≤ _
      have hs := (hP s).2.2.2.2.1 t ht (f s)
      have hb : 0 ≤ Real.exp (M*t) * ‖f s‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      nlinarith [norm_nonneg (P s t (f s))]
    have hb : 0 ≤ Real.exp (M*t) * ‖f‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    nlinarith [norm_nonneg (directSum (fun s => P s t) f)]
  · intro f
    constructor
    · rintro ⟨C, hC, hCt⟩ s
      apply ((hP s).2.2.2.2.2.1 (f s)).mp
      refine ⟨C, hC, fun t ht ht1 => ?_⟩
      have hs := Finset.single_le_sum (fun r _ => hn f t ht.le r) (Finset.mem_univ s)
      exact hs.trans ((hd f t) ▸ hCt t ht ht1)
    · intro hf
      choose C hC hCt using fun s => ((hP s).2.2.2.2.2.1 (f s)).mpr (hf s)
      refine ⟨∑ s, C s, Finset.sum_nonneg (fun s _ => hC s), fun t ht ht1 => ?_⟩
      rw [hd, Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => hCt s t ht ht1
  · intro f hf
    have he (t : ℝ) :
        t⁻¹ * (‖f‖^2 - (inner ℂ f (directSum (fun s => P s t) f)).re) =
          ∑ s, t⁻¹ * (‖f s‖^2 - (inner ℂ (f s) (P s t (f s))).re) := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Complex.re_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      rfl
    simp_rw [he]
    exact tendsto_finsetSum _ (fun s _ => (hP s).2.2.2.2.2.2 (f s) (hf s))

end SFLean.Full.W.RESID313

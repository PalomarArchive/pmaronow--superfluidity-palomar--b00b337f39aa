module

public import SFLean.W.UFK19S.KernelComparison
public import SFLean.W.UFK19S.Modulus
public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19S

open Operators Contrib.BHYP Contrib.HFKA05

theorem norm_le_of_inner_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) (C : ℝ) (hC : 0 ≤ C) (h : ∀ g, ‖inner ℂ g x‖ ≤ C * ‖g‖) : ‖x‖ ≤ C := by
  have hx := h x
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hx
  by_cases hz : ‖x‖ = 0
  · simpa [hz] using hC
  · have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
  (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)

include hκ hG

theorem zero_absolute_pairing
    (Q : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hQ : KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) Q)
    (hb : ∀ t, 0 ≤ t → ∀ f, ‖Q t f‖ ≤ ‖f‖)
    (t : ℝ) (ht : 0 < t) (f g : physicalSpace (periodicFormDomain ι L G)) :
    Integrable (fun z : Periodic ι L × Periodic ι L =>
      ‖(g : PeriodicL2 ι L) z.1‖ * ‖periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2‖ *
        ‖(f : PeriodicL2 ι L) z.2‖) ((periodicLaw ι L).prod (periodicLaw ι L)) ∧
    (∫ z : Periodic ι L × Periodic ι L,
      ‖(g : PeriodicL2 ι L) z.1‖ * ‖periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2‖ *
        ‖(f : PeriodicL2 ι L) z.2‖ ∂((periodicLaw ι L).prod (periodicLaw ι L))) ≤ ‖f‖ * ‖g‖ := by
  let := HFKA06.periodicLaw_finite ι L
  let mf : physicalSpace (periodicFormDomain ι L G) :=
    ⟨modulusLp (periodicLaw ι L) f, physical_modulus_mem ι L G f⟩
  let mg : physicalSpace (periodicFormDomain ι L G) :=
    ⟨modulusLp (periodicLaw ι L) g, physical_modulus_mem ι L G g⟩
  let A (z : Periodic ι L × Periodic ι L) :=
    ‖(g : PeriodicL2 ι L) z.1‖ * ‖periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2‖ *
      ‖(f : PeriodicL2 ι L) z.2‖
  have hae : kernelPair (periodicLaw ι L)
      (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩) mf mg =ᵐ[
        (periodicLaw ι L).prod (periodicLaw ι L)] fun z => (A z : ℂ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (coe_modulusLp (periodicLaw ι L) g),
      Measure.quasiMeasurePreserving_snd.ae (coe_modulusLp (periodicLaw ι L) f)] with z hz₁ hz₂
    change star (modulusLp (periodicLaw ι L) g z.1) *
      periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2 *
        modulusLp (periodicLaw ι L) f z.2 = (A z : ℂ)
    simp [A, hz₁, hz₂, HFKA06.periodicKernel_zero_eq ι L κ hκ G hG,
      abs_of_nonneg ENNReal.toReal_nonneg]
  have haeR := hae.mono (fun z hz => congrArg Complex.re hz)
  have hA : Integrable A ((periodicLaw ι L).prod (periodicLaw ι L)) :=
    (hQ t ht mf mg).1.re.congr haeR
  have heq : (∫ z, A z ∂((periodicLaw ι L).prod (periodicLaw ι L))) =
      (inner ℂ mg (Q t mf)).re := by
    rw [(hQ t ht mf mg).2]
    exact (integral_congr_ae haeR).symm.trans (integral_re (hQ t ht mf mg).1)
  refine ⟨hA, ?_⟩
  calc
    _ = (inner ℂ mg (Q t mf)).re := heq
    _ ≤ ‖inner ℂ mg (Q t mf)‖ := Complex.re_le_norm _
    _ ≤ ‖mg‖ * ‖Q t mf‖ := norm_inner_le_norm _ _
    _ ≤ ‖mg‖ * ‖mf‖ := mul_le_mul_of_nonneg_left (hb t ht.le mf) (norm_nonneg _)
    _ = ‖f‖ * ‖g‖ := by
      change ‖modulusLp (periodicLaw ι L) g‖ * ‖modulusLp (periodicLaw ι L) f‖ = _
      rw [norm_modulusLp, norm_modulusLp, mul_comm]
      rfl

include hκ hG

theorem periodicField_comparison
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M)
    (P Q : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hP : KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G V) P)
    (hQ : KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) Q)
    (hb : ∀ t, 0 ≤ t → ∀ f, ‖Q t f‖ ≤ ‖f‖)
    (t : ℝ) (ht : 0 < t) (f : physicalSpace (periodicFormDomain ι L G)) :
    ‖P t f - Q t f‖ ≤ (Real.exp (M*t)-1) * ‖f‖ := by
  let c := Real.exp (M*t)-1
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM ht.le))
  apply norm_le_of_inner_bound _ (c * ‖f‖) (mul_nonneg hc (norm_nonneg _))
  intro g
  have hA := zero_absolute_pairing ι L κ hκ G hG Q hQ hb t ht f g
  rw [inner_sub_right, (hP t ht f g).2, (hQ t ht f g).2,
    ← integral_sub (hP t ht f g).1 (hQ t ht f g).1]
  calc
    _ ≤ ∫ z, ‖kernelPair (periodicLaw ι L) (periodicKernel ι L κ G V ⟨t, ht⟩) f g z -
        kernelPair (periodicLaw ι L) (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩) f g z‖
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Periodic ι L × Periodic ι L,
        c * (‖(g : PeriodicL2 ι L) z.1‖ *
          ‖periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2‖ *
            ‖(f : PeriodicL2 ι L) z.2‖) ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
      apply integral_mono ((hP t ht f g).1.sub (hQ t ht f g).1).norm (hA.1.const_mul c)
      intro z
      have heq : kernelPair (periodicLaw ι L) (periodicKernel ι L κ G V ⟨t, ht⟩) f g z -
          kernelPair (periodicLaw ι L) (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩) f g z =
          star ((g : PeriodicL2 ι L) z.1) * (periodicKernel ι L κ G V ⟨t, ht⟩ z.1 z.2 -
            periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2) * (f : PeriodicL2 ι L) z.2 := by
        simp only [kernelPair]
        ring
      dsimp only [Pi.sub_apply]
      rw [heq, norm_mul, norm_mul, norm_star]
      calc
        _ ≤ ‖(g : PeriodicL2 ι L) z.1‖ *
            (c * ‖periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2‖) *
              ‖(f : PeriodicL2 ι L) z.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (periodicKernel_sub_zero_bound ι L κ hκ G hG V hV M hM hbound ⟨t, ht⟩ z.1 z.2)
            (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ c * (‖f‖ * ‖g‖) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hA.2 hc
    _ = c * ‖f‖ * ‖g‖ := by ring

end SFLean.Full.W.UFK19S

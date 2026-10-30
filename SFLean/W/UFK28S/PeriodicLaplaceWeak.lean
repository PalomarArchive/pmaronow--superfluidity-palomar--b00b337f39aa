module

public import SFLean.Full.Contrib.UFK28S.KernelEstimates
public import SFLean.W.UFK28.PeriodicLaplaceWeak

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28S

open Operators Contrib.BHYP Contrib.HFKA Contrib.HFKA05 Contrib.UFK
open Contrib.UFK28 Contrib.UFK28S HFKA06 HFKA

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem exitPair_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (f g : PeriodicL2 ι L) (n : ℕ) :
    exitPair ι L κ G f g n =
      (∫ z, kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ univ (fun _ => 0) ⟨bufferTime n, bufferTime_pos n⟩)
        f g z ∂((periodicLaw ι L).prod (periodicLaw ι L))) -
      ∫ z, kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G (fun _ => 0) ⟨bufferTime n, bufferTime_pos n⟩)
        f g z ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
  unfold exitPair
  have he : kernelPair (periodicLaw ι L)
      (fun x y => periodicKernel ι L κ univ (fun _ => 0)
          ⟨bufferTime n, bufferTime_pos n⟩ x y -
        periodicKernel ι L κ G (fun _ => 0)
          ⟨bufferTime n, bufferTime_pos n⟩ x y) f g =
      fun z => kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ univ (fun _ => 0) ⟨bufferTime n, bufferTime_pos n⟩) f g z -
      kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G (fun _ => 0) ⟨bufferTime n, bufferTime_pos n⟩) f g z := by
    funext z
    simp only [kernelPair]
    ring
  rw [he]
  exact integral_sub (kernelPair_zero_integrable ι L κ hκ univ isOpen_univ _ f g)
    (kernelPair_zero_integrable ι L κ hκ G hG _ f g)

theorem exitPair_scaled_tendsto (hbound : PeriodicExitPairBoundStatement)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ G)
    (hfm : MemLp f 2 (periodicLaw ι L)) (g : PeriodicL2 ι L) :
    Tendsto (fun n => ((bufferTime n)⁻¹ : ℂ) *
      star (exitPair ι L κ G (hfm.toLp f) g n)) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := hbound ι L κ hκ G hG f hf hc hs hfm
  have hnorm (n : ℕ) :
      ‖((bufferTime n)⁻¹ : ℂ) * star (exitPair ι L κ G (hfm.toLp f) g n)‖ ≤
        C * (bufferTime n)^3 * ‖g‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (bufferTime_pos n), norm_star]
    calc
      _ ≤ (bufferTime n)⁻¹ * (C * (bufferTime n)^4 * ‖g‖) :=
        mul_le_mul_of_nonneg_left (hb g n) (inv_nonneg.mpr (bufferTime_pos n).le)
      _ = _ := by field_simp
  have hmajor : Tendsto (fun n => C * (bufferTime n)^3 * ‖g‖) atTop (𝓝 0) := by
    simpa using ((bufferTime_tendsto.pow 3).const_mul C).mul_const ‖g‖
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hnorm hmajor

theorem coefficient_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (P : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hpair : KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) P)
    (v u : weightedCore ι L κ G) (n : ℕ) :
    inner ℂ (((bufferTime n)⁻¹ : ℂ) •
      (formEmbedding ι L κ G v - P (bufferTime n) (formEmbedding ι L κ G v)))
      (formEmbedding ι L κ G u) =
      freeCoefficient ι L κ (formEmbedding ι L κ G v) (formEmbedding ι L κ G u) n +
        ((bufferTime n)⁻¹ : ℂ) * star (exitPair ι L κ G
          (formEmbedding ι L κ G v) (formEmbedding ι L κ G u) n) := by
  have hp := (hpair (bufferTime n) (bufferTime_pos n)
    (formEmbedding ι L κ G v) (formEmbedding ι L κ G u)).2
  have hconj : inner ℂ (P (bufferTime n) (formEmbedding ι L κ G v))
      (formEmbedding ι L κ G u) = star (∫ z, kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G (fun _ => 0) ⟨bufferTime n, bufferTime_pos n⟩)
        (formEmbedding ι L κ G v) (formEmbedding ι L κ G u) z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))) := by
    rw [← hp]
    exact (inner_conj_symm _ _).symm
  rw [inner_smul_left, inner_sub_left, hconj, freeCoefficient,
    exitPair_eq ι L κ hκ G hG, star_sub]
  simp only [map_inv₀, Complex.conj_ofReal]
  change (bufferTime n : ℂ)⁻¹ *
    (inner ℂ ((formEmbedding ι L κ G v :
      physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L)
      ((formEmbedding ι L κ G u :
        physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L) - _) = _
  ring

theorem PeriodicSmoothWeakGeneratorStatement_of_kernel_estimates
    (hfree : PeriodicFreeCoefficientStatement) (hexit : PeriodicExitPairBoundStatement) :
    PeriodicSmoothWeakGeneratorStatement := by
  intro ι _ _ L κ hκ G hG P hpair _ v hv u
  obtain ⟨w, hw, hv⟩ := hv
  obtain ⟨f, hf, hc, hs, hfm, hfd, rfl⟩ := hw
  have hvscalar : ((formEmbedding ι L κ G v :
      physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L) = hfm.toLp f := by
    change scalar (v : FormJet (PeriodicL2 ι L) ι) = hfm.toLp f
    rw [hv, scalar_jetScale]
    rfl
  have h₁ := hfree ι L κ hκ f hf hfm (formEmbedding ι L κ G u)
  have h₂ := exitPair_scaled_tendsto ι L hexit κ hκ G hG f hf hc hs hfm
    (formEmbedding ι L κ G u)
  have hsum := h₁.add h₂
  rw [add_zero, scaledSmooth_green ι L κ hκ G f hf hfm hfd v u hv] at hsum
  convert hsum using 1
  funext n
  rw [coefficient_split ι L κ hκ G hG P hpair v u n, hvscalar]

theorem PeriodicLaplaceWeakStatement_of_kernel_estimates
    (hfree : PeriodicFreeCoefficientStatement) (hexit : PeriodicExitPairBoundStatement) :
    SFLean.Full.Contrib.UFK.PeriodicLaplaceWeakStatement :=
  UFK28.PeriodicLaplaceWeakStatement_of_generator
    (PeriodicSmoothWeakGeneratorStatement_of_kernel_estimates hfree hexit)

end SFLean.Full.W.UFK28S

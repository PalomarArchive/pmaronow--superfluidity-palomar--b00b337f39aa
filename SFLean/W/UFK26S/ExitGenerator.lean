module

public import SFLean.W.UFK26S.PairingEstimate
public import SFLean.Full.Contrib.UFK26.ExitGenerator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK26S

open Contrib.BHYP Contrib.HFKA Contrib.UFK

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exitKernelCorrection_tendsto (G : Set (Euclidean ι)) (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (v : HFKA02.formSubmodule G)
    (hv : (v : HFKA02.Jet ι) ∈ euclideanSmoothJets ι G)
    (u : HFKA02.formSubmodule G) :
    Tendsto (Contrib.UFK26.euclideanExitKernelCorrection G v u) atTop (𝓝 0) := by
  let f : EuclideanL2 ι := Operators.scalar (v : HFKA02.Jet ι)
  let g : EuclideanL2 ι := Operators.scalar (u : HFKA02.Jet ι)
  have hf : Integrable f (euclideanLaw ι) := form_scalar_integrable G hG hb v
  have hg : Integrable g (euclideanLaw ι) := form_scalar_integrable G hG hb u
  obtain ⟨F, hFs, hFc, hFG, hFm, hdm, hvF⟩ := hv
  obtain ⟨δ, hδ, hδG⟩ := hFc.exists_cthickening_subset_open hG hFG
  obtain ⟨c, C, hc, hC, htail⟩ := coordinate_bridge_gaussian_tail ι
  have hfF : f =ᵐ[euclideanLaw ι] F := by
    dsimp [f]
    rw [hvF]
    exact hFm.coeFn_toLp
  have hsupport : ∀ᵐ y ∂euclideanLaw ι, f y ≠ 0 → y ∈ tsupport F := by
    filter_upwards [hfF] with y hy hfy
    exact subset_closure (show F y ≠ 0 from by rwa [← hy])
  let B : ℝ := (∫ x, ‖g x‖ ∂euclideanLaw ι) * (∫ y, ‖f y‖ ∂euclideanLaw ι)
  have hlimit : Tendsto
      (fun n : ℕ => ((bufferTime n)⁻¹ * exitMajorant ι δ c C (bufferTime n)) * B)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (exitMajorant_scaled_tendsto hδ hc).mul_const B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlimit
  unfold Contrib.UFK26.euclideanExitKernelCorrection
  rw [norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (HFKA.bufferTime_pos n)]
  have hbound := kernelPair_difference_bound G (tsupport F) hG hδ hδG hC htail
    ⟨bufferTime n, HFKA.bufferTime_pos n⟩ f g hf hg hsupport
  calc
    _ ≤ (bufferTime n)⁻¹ * (exitMajorant ι δ c C (bufferTime n) * B) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (HFKA.bufferTime_pos n).le)
    _ = _ := by ring

theorem exitGeneratorError_eq_correction (G : Set (Euclidean ι))
    (P : ℝ → HFKA02.Space ι G →L[ℂ] HFKA02.Space ι G)
    (hP : Contrib.HFKA02.KernelSemigroup ι G P)
    (v u : HFKA02.formSubmodule G) (n : ℕ) :
    inner ℂ
      (((bufferTime n)⁻¹ : ℂ) •
        (HFKA02.formEmbedding G v - P (bufferTime n) (HFKA02.formEmbedding G v)))
      (HFKA02.formEmbedding G u) - freeGeneratorCoefficient G v u n =
        Contrib.UFK26.euclideanExitKernelCorrection G v u n := by
  have hpair := (hP.1 (bufferTime n) (HFKA.bufferTime_pos n)
    (HFKA02.formEmbedding G v) (HFKA02.formEmbedding G u)).2
  have hscalar (w : HFKA02.formSubmodule G) :
      (HFKA02.formEmbedding G w : EuclideanL2 ι) =
        Operators.scalar (w : HFKA02.Jet ι) := rfl
  simp only [hscalar] at hpair
  have hsym : inner ℂ (P (bufferTime n) (HFKA02.formEmbedding G v))
      (HFKA02.formEmbedding G u) =
      star (inner ℂ (HFKA02.formEmbedding G u)
        (P (bufferTime n) (HFKA02.formEmbedding G v))) :=
    (inner_conj_symm _ _).symm
  rw [freeGeneratorCoefficient, Contrib.UFK26.euclideanExitKernelCorrection,
    inner_smul_left, inner_sub_left, hsym, hpair]
  have he : inner ℂ (HFKA02.formEmbedding G v) (HFKA02.formEmbedding G u) =
      inner ℂ (Operators.scalar (v : HFKA02.Jet ι))
        (Operators.scalar (u : HFKA02.Jet ι)) := rfl
  rw [he]
  simp only [← starRingEnd_apply, map_inv₀, Complex.conj_ofReal, map_sub]
  ring

theorem EuclideanExitGeneratorErrorStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanExitGeneratorErrorStatement := by
  intro ι _ _ G hG hb P hP v hv u
  have h := exitKernelCorrection_tendsto G hG hb v hv u
  exact h.congr' (Eventually.of_forall (fun n =>
    (exitGeneratorError_eq_correction G P hP v u n).symm))

end SFLean.Full.W.UFK26S

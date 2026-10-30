module

public import SFLean.Full.Slabs.Observables
public import OAI.Analysis.HardSphere.Kernels.FiniteKernelPi
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

lemma measurable_adjacentCuts (β δ : Duration) (j : Fin (slabCount β δ)) :
    Measurable (adjacentCuts (N := N) (X := X) β δ j) :=
  (measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j))

lemma product_coordinate_moment {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace A] (μ : ι → Measure A) [∀ i, SigmaFinite (μ i)]
    (f : A → ℝ≥0∞) (hf : Measurable f) (i : ι) :
    (∫⁻ p, f (p i) ∂Measure.pi μ) =
      (∏ j ∈ Finset.univ.erase i, μ j univ) * ∫⁻ x, f x ∂μ i := by
  rw [← lintegral_map hf (measurable_pi_apply i), Measure.pi_map_eval,
    lintegral_smul_measure, smul_eq_mul]

lemma measurable_rawProduct (G : Gas N X) (β δ : Duration)
    (hraw : ∀ s : Duration, Measurable (rawSlab G s))
    (B : Fin (slabCount β δ) → ℝ≥0∞) (hB : ∀ j, B j < ⊤)
    (hmass : ∀ j c, kernelMass G (slabDuration β δ j) c ≤ B j) :
    Measurable (rawProduct G β δ) := by
  let κ (j : Fin (slabCount β δ)) : Kernel (Cuts N X β δ) (Slab N X) :=
    ⟨fun c => rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c),
      (hraw _).comp (measurable_adjacentCuts β δ j)⟩
  haveI (j : Fin (slabCount β δ)) : IsFiniteKernel (κ j) :=
    ⟨B j, hB j, fun c => hmass j _⟩
  have heq : rawProduct G β δ =
      OAI.HardSphere.Comparison.finiteKernelPi κ := by
    funext c
    exact (OAI.HardSphere.Comparison.finiteKernelPi_apply κ c).symm
  rw [heq]
  exact Kernel.measurable _

lemma measurable_markedProduct (G : Gas N X) (β δ : Duration)
    (hprod : Measurable (rawProduct G β δ))
    (hfinite : ∀ c, IsFiniteMeasure (rawProduct G β δ c)) :
    Measurable (fun c => (rawProduct G β δ c).map (fun p => (c,p))) := by
  let κ : Kernel (Cuts N X β δ) (Pieces N X β δ) := ⟨_, hprod⟩
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hE hfinite

theorem piece_memLp_of_raw_bounds (G : Gas N X) (β δ : Duration)
    (hpiece : Measurable G.piece) (hconf : MeasurableSet G.configurations)
    (hZ : G.Z β ≠ 0) (hcut : IsFiniteMeasure (cutMeasure G))
    (hraw : ∀ s : Duration, Measurable (rawSlab G s))
    (hmass : ∀ s : Duration, ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ c, kernelMass G s c ≤ B)
    (hmoment : ∀ s : Duration, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Y Z,
      Y ∈ G.configurations → Z ∈ G.configurations →
      (∫⁻ d, ENNReal.ofReal (‖G.piece d‖ ^ 2) ∂rawSlab G s (Y,Z)) ≤ C)
    (j : Fin (slabCount β δ)) :
    MemLp (fun w => G.piece (w.2 j)) 2 (decomposedLaw G β δ) := by
  classical
  letI := hcut
  haveI : IsFiniteMeasure (cutBase G β δ) := by
    change IsFiniteMeasure (Measure.pi (fun _ : Fin (slabCount β δ) => cutMeasure G))
    infer_instance
  choose B hB hmass using hmass
  choose C hC hmoment using hmoment
  haveI (s : Duration) (c) : IsFiniteMeasure (rawSlab G s c) :=
    ⟨(hmass s c).trans_lt (hB s)⟩
  have hprod := measurable_rawProduct G β δ hraw
    (fun k => B (slabDuration β δ k)) (fun k => hB _)
    (fun k c => hmass _ c)
  haveI (c : Cuts N X β δ) : IsFiniteMeasure (rawProduct G β δ c) := by
    change IsFiniteMeasure (Measure.pi (fun k =>
      rawSlab G (slabDuration β δ k) (adjacentCuts β δ k c)))
    infer_instance
  have hmarked := measurable_markedProduct G β δ hprod (fun _ => inferInstance)
  have hf : Measurable (fun w : Decomposed N X β δ => G.piece (w.2 j)) :=
    hpiece.comp ((measurable_pi_apply j).comp measurable_snd)
  apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr hZ)
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hf.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)).mp
  apply ne_of_lt
  let D : ℝ≥0∞ := (∏ k ∈ Finset.univ.erase j, B (slabDuration β δ k)) *
    C (slabDuration β δ j)
  have hD : D < ⊤ := ENNReal.mul_lt_top
    (ENNReal.prod_lt_top fun k _ => hB _) (hC _)
  have hcuts : ∀ᵐ c ∂cutBase G β δ, ∀ k, c k ∈ G.configurations := by
    apply ae_all_iff.mpr
    intro k
    exact (Measure.quasiMeasurePreserving_eval (fun _ => cutMeasure G) k).ae
      (ae_restrict_mem hconf)
  calc
    (∫⁻ w, ENNReal.ofReal (‖G.piece (w.2 j)‖ ^ 2)
        ∂(cutBase G β δ).bind (fun c => (rawProduct G β δ c).map (fun p => (c,p))))
        ≤ ∫⁻ c, ∫⁻ w, ENNReal.ofReal (‖G.piece (w.2 j)‖ ^ 2)
          ∂(rawProduct G β δ c).map (fun p => (c,p)) ∂cutBase G β δ :=
      Measure.lintegral_bind_le _ _ hmarked.aemeasurable
    _ ≤ ∫⁻ _c, D ∂cutBase G β δ := by
      apply lintegral_mono_ae
      filter_upwards [hcuts] with c hc
      rw [lintegral_map (hf.norm.pow_const 2).ennreal_ofReal measurable_prodMk_left]
      rw [rawProduct, product_coordinate_moment _ (fun d => ENNReal.ofReal
        (‖G.piece d‖ ^ 2)) (hpiece.norm.pow_const 2).ennreal_ofReal]
      exact mul_le_mul'
        (Finset.prod_le_prod fun k _ => hmass _ _)
        (hmoment _ _ _ (hc j) (hc (nextIndex j)))
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hD (measure_lt_top _ _)

end SFLean.Full.W.SLW037

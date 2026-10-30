module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SFLean.Full.W.F2LTO031

variable {X : Type} [MeasurableSpace X]

/-- The density and its difference from one in L² force the reference law to be finite. -/
lemma finite_reference_of_memLp_chiSq (ν μ : Measure X)
    (hac : ν ≪ μ)
    (hLp : MemLp (fun x => (ν.rnDeriv μ x).toReal) 2 μ)
    (hchi : SFLean.Variance.chiSq ν μ < ∞) : IsFiniteMeasure μ := by
  have hm : Measurable (fun x => (ν.rnDeriv μ x).toReal - 1) :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub measurable_const
  have hi : Integrable (fun x => ((ν.rnDeriv μ x).toReal - 1) ^ 2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hm.pow_const 2).aestronglyMeasurable (ae_of_all μ (fun _ => sq_nonneg _))).1
    simpa only [SFLean.Variance.chiSq, ite_eq_left hac] using hchi.ne
  have hd : MemLp (fun x => (ν.rnDeriv μ x).toReal - 1) 2 μ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi
  have hone : MemLp (fun _ : X => (1 : ℝ)) 2 μ := by
    convert hLp.sub hd using 1
    ext x
    simp
  exact ⟨((memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).1 hone).resolve_left one_ne_zero⟩

variable {Y : Type} [MeasurableSpace Y]

/-- The outgoing law of the transported kernel is the transported outgoing law. -/
lemma bind_conjugate (μ : Measure X) (Q : Kernel Y Y) (e : X ≃ᵐ Y) :
    μ.bind ((Q.comap e e.measurable).map e.symm) =
      ((μ.map e).bind Q).map e.symm := by
  rw [Measure.map_comp _ Q e.symm.measurable]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_map_equiv]
  simp only [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply]

/-- Density transport with an s-finite numerator and a sigma-finite reference law. -/
lemma rnDeriv_map_equiv (ν μ : Measure X) [SFinite ν] [SigmaFinite μ]
    (hac : ν ≪ μ) (e : X ≃ᵐ Y) :
    (fun x => (ν.map e).rnDeriv (μ.map e) (e x)) =ᵐ[μ] ν.rnDeriv μ := by
  have : SigmaFinite (μ.map e) := e.measurableEmbedding.sigmaFinite_map
  have hD : (μ.map e).withDensity (fun y => ν.rnDeriv μ (e.symm y)) =
      (μ.withDensity (ν.rnDeriv μ)).map e := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply e.measurable hs,
      withDensity_apply _ (e.measurable hs)]
    simpa only [Function.comp_apply, e.symm_apply_apply] using
      (setLIntegral_map (μ := μ) hs
        ((Measure.measurable_rnDeriv ν μ).comp e.symm.measurable) e.measurable)
  have h := Measure.rnDeriv_withDensity (μ.map e)
    ((Measure.measurable_rnDeriv ν μ).comp e.symm.measurable)
  simp only [Function.comp_def] at h
  rw [hD, Measure.withDensity_rnDeriv_eq ν μ hac] at h
  filter_upwards [e.measurableEmbedding.ae_map_iff.mp h] with x hx
  simpa only [e.symm_apply_apply] using hx

/-- Exact divergence transport under absolute continuity. -/
lemma chiSq_map_equiv (ν μ : Measure X) [SigmaFinite μ]
    (hac : ν ≪ μ) (e : X ≃ᵐ Y) :
    SFLean.Variance.chiSq (ν.map e) (μ.map e) = SFLean.Variance.chiSq ν μ := by
  have : SFinite ν := sFinite_of_absolutelyContinuous hac
  simp only [SFLean.Variance.chiSq, ite_eq_left hac, ite_eq_left (hac.map e.measurable)]
  rw [lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [rnDeriv_map_equiv ν μ hac e] with x hx
  rw [hx]

/-- Absolute continuity carries the coordinate agreement to the destination of the move. -/
lemma preserves_conjugate {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (Q : Kernel Y Y) (e : X ≃ᵐ Y)
    (Φ : X → Z) (Ψ : Y → W) (f : Z ≃ W)
    (hΦ : ∀ᵐ x ∂μ, Ψ (e x) = f (Φ x))
    (hac : μ.bind ((Q.comap e e.measurable).map e.symm) ≪ μ)
    (hP : SFLean.Variance.Preserves (μ.map e) Ψ Q) :
    SFLean.Variance.Preserves μ Φ ((Q.comap e e.measurable).map e.symm) := by
  have hin : ∀ᵐ x ∂μ, ∀ᵐ x' ∂((Q.comap e e.measurable).map e.symm) x,
      Ψ (e x') = f (Φ x') :=
    Measure.ae_ae_of_ae_bind (Kernel.aemeasurable _) (hac hΦ)
  have hp := e.measurableEmbedding.ae_map_iff.mp hP
  filter_upwards [hΦ, hin, hp] with x hx hix hpx
  have hout : ∀ᵐ x' ∂((Q.comap e e.measurable).map e.symm) x,
      Ψ (e x') = Ψ (e x) := by
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply]
    apply e.symm.measurableEmbedding.ae_map_iff.mpr
    simpa only [e.apply_symm_apply] using hpx
  filter_upwards [hix, hout] with x' hx' hpx'
  exact f.injective (hx'.symm.trans (hpx'.trans hx))

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR in
/-- Transport the generic surgery conclusions to marked slabs and their cuts. -/
theorem KernelTransportBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.KernelTransportBridgeStatementV2 := by
  intro c _ p _ A ha h1 h3
  rcases ha with ⟨hs, hsi, _, _, _, _, _, _, _, _, _, hμ, _, hExpose, _⟩
  let e : Marked p ≃ᵐ (model A).X :=
    { A.stateEquiv with measurable_toFun := hs, measurable_invFun := hsi }
  change (model A).μ = (markedSlab p).map e at hμ
  have hQ : liftedQ A = ((model A).Q.comap e e.measurable).map e.symm := by
    simp only [liftedQ, dite_eq_left hs]
    rfl
  have hbind : (markedSlab p).bind (liftedQ A) =
      ((model A).μ.bind (model A).Q).map e.symm := by
    rw [hQ, bind_conjugate, ← hμ]
  have hμinv : (model A).μ.map e.symm = markedSlab p := by
    rw [hμ]
    exact e.map_symm_map
  have hac : (markedSlab p).bind (liftedQ A) ≪ markedSlab p := by
    simpa only [hbind, hμinv] using h1.1.map e.symm.measurable
  have : IsFiniteMeasure (model A).μ :=
    finite_reference_of_memLp_chiSq _ _ h1.1 h1.2.1 h1.2.2.1
  refine ⟨hac, ?_, ?_⟩
  · rw [hbind, ← hμinv]
    exact chiSq_map_equiv _ _ h1.1 e.symm
  · have hpres : SFLean.Variance.Preserves (markedSlab p) (expose p) (liftedQ A) := by
      rw [hQ]
      apply preserves_conjugate (markedSlab p) (model A).Q e
        (expose p) (model A).exposed A.expEquiv hExpose
      · simpa only [hQ] using hac
      · simpa only [← hμ] using h3.1
    filter_upwards [hpres] with z hz
    filter_upwards [hz] with z' hz'
    exact congrArg (fun E : Exposed p => E.1) hz'

end SFLean.Full.W.F2LTO031

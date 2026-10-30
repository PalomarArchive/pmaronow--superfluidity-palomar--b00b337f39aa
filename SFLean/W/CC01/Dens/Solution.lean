module

public import SFLean.W.CC01.Dens.CutSelection

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Contrib.CC01.Dens

theorem singleFrameIdentity_holds : SingleFrameIdentityStatement := by
  intro hb he ha hx hw hf hp hv p hs L σ τ hagree yz f hfm
  let F : (Row p → RowPath p) → ℝ≥0∞ := fun ω =>
    if selected p (rowSample p yz τ ω,L) then
      f (rowSample p yz τ ω,L) * allocationWeight p (rowSample p yz τ ω) L else 0
  have hm : Measurable (fun ω => (rowSample p yz τ ω,L)) :=
    (measurable_rowSample p yz τ).prodMk measurable_const
  have hF : Measurable F := Measurable.ite ((hx p hs).2.preimage hm)
    ((hfm.comp hm).mul ((measurable_allocationWeight p L).comp (measurable_rowSample p yz τ)))
    measurable_const
  let H : Exposed p → ℝ≥0∞ := fun E =>
    ∫⁻ z, f z * fiberWeight p L E z ∂matchingMeasure p E τ
  have hH : Measurable H := measurable_finite_lintegral (fun E => matchingMeasure p E τ)
    (SFLean.Full.W.LTX021.measurable_matchingMeasure hb p hs τ)
    (fun E => SFLean.Full.W.LTX020.matchingMeasure_finite p E τ) _
    ((hfm.comp measurable_snd).mul (measurable_fiberWeight hx p hs L))
  have hframe : Measurable (frame p L σ yz) :=
    (measurable_frame p L σ).comp (measurable_const.prodMk measurable_id)
  letI := cutRows_finite p L yz τ
  rw [slabComponent_selected_test p L yz τ f hfm, frameComponent,
    lintegral_smul_measure, smul_eq_mul, lintegral_map hH hframe]
  congr 1
  dsimp only [H]
  simp_rw [matching_frame_weighted_test hb hx p hs L σ τ hagree yz _ f hfm]
  rw [frozenRow_eq_masked p L σ τ hagree yz]
  have hcomp :
      @compl (Finset (Row p))
        (@BooleanAlgebra.toCompl _ (@Finset.booleanAlgebra (Row p) (Fin.fintype p.N)
          (fun a b => Classical.propDecidable (a = b)))) (retained p L) =
        (retained p L)ᶜ := by
    ext i
    simp only [Finset.mem_compl]
  have hsplit := lintegral_pi_splice (cutRows p L yz τ) (retained p L)
    (fun _ => ContinuousMap.const Time 0) F hF
  simpa only [hcomp, F] using hsplit

theorem frozenStratumRectangles_holds : FrozenStratumRectanglesStatement :=
  frozenStratumRectangles_of_singleFrame singleFrameIdentity_holds

end SFLean.Full.W.CC01.Dens

namespace SFLean.Full.W.CC01

theorem DensityFactorizationStatement_holds : SFLean.Full.Torus.DensityFactorizationStatement :=
  Dens.densityFactorization_of_singleFrame Dens.singleFrameIdentity_holds

end SFLean.Full.W.CC01

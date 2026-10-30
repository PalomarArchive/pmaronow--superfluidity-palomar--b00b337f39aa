module

public import SFLean.W.RESID20.PiBind
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH012.Splitting
public import SFLean.W.F2SAN006.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20
open SFLean.Full.Defs.Paths

theorem mixed_euclidean_split_integral (N : ℕ) (d : Fin N → Duration)
    (X Z : Start N) (F G : (Fin N → ContainerPath 1) → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ w, F (fun i => (splitEuclidean 1 (d i) (d i) (w i)).2.1) *
      G (fun i => (splitEuclidean 1 (d i) (d i) (w i)).2.2)
      ∂Measure.pi (fun i => euclideanBridge 1 (addDuration (d i) (d i))
        (fun _ => X i) (fun _ => Z i))) =
    ∫⁻ Y,
      (∫⁻ w, F w ∂Measure.pi (fun i => euclideanBridge 1 (d i)
        (fun _ => X i) (fun _ => Y i))) *
      (∫⁻ w, G w ∂Measure.pi (fun i => euclideanBridge 1 (d i)
        (fun _ => Y i) (fun _ => Z i))) ∂configurationLebesgue N := by
  let μ (i : Fin N) := euclideanBridge 1 (addDuration (d i) (d i))
    (fun _ => X i) (fun _ => Z i)
  let K (i : Fin N) (Y : Start 1) : Measure (SplitSpace 1) :=
    ((euclideanBridge 1 (d i) (fun _ => X i) Y).prod
      (euclideanBridge 1 (d i) Y (fun _ => Z i))).map (Prod.mk Y)
  have hK (i : Fin N) : Measurable (K i) := by
    exact SFLean.Full.W.PATH012.measurable_family_attach
      (SFLean.Full.W.PATH012.measurable_family_prod
        (SFLean.Full.W.PATH024.measurable_euclideanBridge 1 (d i)).of_uncurry_left
        (SFLean.Full.W.PATH024.measurable_euclideanBridge 1 (d i)).of_uncurry_right
        (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite 1 (d i) _ Y)
        (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite 1 (d i) Y _))
      (fun Y => by
        let := SFLean.Full.W.PATH012.euclideanBridge_finite 1 (d i) (fun _ => X i) Y
        let := SFLean.Full.W.PATH012.euclideanBridge_finite 1 (d i) Y (fun _ => Z i)
        infer_instance)
  have hfinite (i : Fin N) (Y : Start 1) : IsFiniteMeasure (K i Y) := by
    let := SFLean.Full.W.PATH012.euclideanBridge_finite 1 (d i) (fun _ => X i) Y
    let := SFLean.Full.W.PATH012.euclideanBridge_finite 1 (d i) Y (fun _ => Z i)
    dsimp only [K]
    infer_instance
  have hsplit (i : Fin N) :
      (μ i).map (splitEuclidean 1 (d i) (d i)) =
        (configurationLebesgue 1).bind (K i) :=
    SFLean.Full.W.PATH018.euclidean_split 1 (d i) (d i) _ _
  let H (p : Fin N → SplitSpace 1) : ℝ≥0∞ :=
    F (fun i => (p i).2.1) * G (fun i => (p i).2.2)
  have hH : Measurable H :=
    (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))
  have (i : Fin N) : IsFiniteMeasure (μ i) :=
    SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  have (i : Fin N) : IsFiniteMeasure ((μ i).map (splitEuclidean 1 (d i) (d i))) :=
    inferInstance
  have (i : Fin N) : IsFiniteMeasure ((configurationLebesgue 1).bind (K i)) :=
    hsplit i ▸ inferInstance
  have : SigmaFinite (configurationLebesgue 1) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  calc
    _ = ∫⁻ p, H p ∂Measure.pi (fun i => (configurationLebesgue 1).bind (K i)) := by
      simp_rw [← hsplit]
      rw [← Measure.pi_map_pi (fun i =>
        (SFLean.Full.W.PATH012.continuous_splitEuclidean 1 (d i) (d i)).measurable.aemeasurable)]
      have hmap : Measurable (fun w : Fin N → ContainerPath 1 =>
          fun i => splitEuclidean 1 (d i) (d i) (w i)) :=
        Measurable.of_eval fun i =>
          (SFLean.Full.W.PATH012.continuous_splitEuclidean 1 (d i) (d i)).measurable.comp
            (measurable_pi_apply i)
      exact (lintegral_map hH hmap).symm
    _ = ∫⁻ Y, ∫⁻ p, H p ∂Measure.pi (fun i => K i (Y i))
        ∂Measure.pi (fun _ : Fin N => configurationLebesgue 1) :=
      lintegral_pi_bind _ K hK hfinite H hH
    _ = ∫⁻ Y,
        (∫⁻ w, F w ∂Measure.pi (fun i => euclideanBridge 1 (d i) (fun _ => X i) (Y i))) *
        (∫⁻ w, G w ∂Measure.pi (fun i => euclideanBridge 1 (d i) (Y i) (fun _ => Z i)))
        ∂Measure.pi (fun _ : Fin N => configurationLebesgue 1) := by
      apply lintegral_congr
      intro Y
      let l (i : Fin N) := euclideanBridge 1 (d i) (fun _ => X i) (Y i)
      let r (i : Fin N) := euclideanBridge 1 (d i) (Y i) (fun _ => Z i)
      have (i : Fin N) : IsFiniteMeasure (l i) := SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
      have (i : Fin N) : IsFiniteMeasure (r i) := SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
      change (∫⁻ p, H p ∂Measure.pi (fun i => ((l i).prod (r i)).map (Prod.mk (Y i)))) = _
      rw [← Measure.pi_map_pi (fun _ => measurable_prodMk_left.aemeasurable),
        lintegral_map hH (by fun_prop)]
      have hp := measurePreserving_arrowProdEquivProdArrow
        (ContainerPath 1) (ContainerPath 1) (Fin N) l r
      have he := hp.symm (MeasurableEquiv.arrowProdEquivProdArrow
        (ContainerPath 1) (ContainerPath 1) (Fin N))
      rw [← he.lintegral_comp (by fun_prop)]
      exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable
    _ = _ := by
      have : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
      have he := measurePreserving_pi
        (fun _ : Fin N => configurationLebesgue 1) (fun _ : Fin N => euclideanLebesgue)
        (fun _ => measurePreserving_funUnique euclideanLebesgue (Fin 1))
      have hY (Y : Fin N → Start 1) (i : Fin N) : (fun _ : Fin 1 => Y i 0) = Y i := by
        funext j
        exact congrArg (Y i) (Subsingleton.elim _ _)
      convert he.lintegral_comp_emb
        (MeasurableEquiv.piCongrRight (fun _ : Fin N =>
          MeasurableEquiv.funUnique (Fin 1) R3)).measurableEmbedding
        (fun Y : Start N =>
          (∫⁻ w, F w ∂Measure.pi (fun i => euclideanBridge 1 (d i)
            (fun _ => X i) (fun _ => Y i))) *
          (∫⁻ w, G w ∂Measure.pi (fun i => euclideanBridge 1 (d i)
            (fun _ => Y i) (fun _ => Z i)))) using 1
      apply lintegral_congr
      intro Y
      change _ =
        (∫⁻ w, F w ∂Measure.pi (fun i => euclideanBridge 1 (d i)
          (fun _ => X i) (fun _ => Y i 0))) *
        (∫⁻ w, G w ∂Measure.pi (fun i => euclideanBridge 1 (d i)
          (fun _ => Y i 0) (fun _ => Z i)))
      simp_rw [hY]
      rfl

end SFLean.Full.W.RESID20

module

public import SFLean.W.LNX044.MidpointEvents

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX044

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def oneParticle (z : SFLean.Full.Defs.Paths.ContainerPath 1) : Path :=
  SFLean.Full.Defs.Paths.containerParticlePath 1 z 0

theorem continuous_oneParticle : Continuous oneParticle := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => q.1 q.2 0)
  fun_prop

theorem one_bridge (t : Duration) (x y : R3) :
    (SFLean.Full.Defs.Paths.euclideanBridge 1 t (fun _ => x) (fun _ => y)).map oneParticle =
      bridgeMeasure t x y := by
  unfold SFLean.Full.Defs.Paths.euclideanBridge bridgeMeasure bridgeLaw
  rw [Measure.map_smul _ continuous_oneParticle.measurable.aemeasurable]
  simp only [SFLean.Full.Defs.Paths.endpointWeight, Fin.prod_univ_one]
  rfl

theorem oneBridge_finite (t : Duration) (X Y : SFLean.Full.Defs.Paths.Start 1) :
    IsFiniteMeasure (SFLean.Full.Defs.Paths.euclideanBridge 1 t X Y) := by
  letI := (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1 t X Y).1
  apply Measure.smul_finite
  unfold SFLean.Full.Defs.Paths.endpointWeight
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

theorem half_integral_split (t : Duration) (x y : R3) (A B : Set Path)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ w, A.indicator (1 : Path → ℝ≥0∞) (prefixPath t w) * B.indicator (1 : Path → ℝ≥0∞) (suffixPath t w)
      ∂bridgeMeasure ⟨2*t.val, mul_pos (by norm_num) t.property⟩ x y) =
      ∫⁻ u, ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (u-x)) *
        ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (y-u)) *
        bridgeLaw t x u A * bridgeLaw t u y B ∂leb := by
  let X : SFLean.Full.Defs.Paths.Start 1 := fun _ => x
  let Y : SFLean.Full.Defs.Paths.Start 1 := fun _ => y
  let F (z : SFLean.Full.Defs.Paths.SplitSpace 1) : ℝ≥0∞ :=
    A.indicator (1 : Path → ℝ≥0∞) (oneParticle z.2.1) * B.indicator (1 : Path → ℝ≥0∞) (oneParticle z.2.2)
  have hF : Measurable F :=
    (((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).comp
      (continuous_oneParticle.measurable.comp measurable_snd.fst)).mul
    (((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).comp
      (continuous_oneParticle.measurable.comp measurable_snd.snd))
  have hpre : Continuous (prefixPath t) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : Path × Time => q.1 (SFLean.Full.Defs.Paths.prefixTime t t q.2))
    unfold SFLean.Full.Defs.Paths.prefixTime
    fun_prop
  have hsuf : Continuous (suffixPath t) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : Path × Time => q.1 (SFLean.Full.Defs.Paths.suffixTime t t q.2))
    unfold SFLean.Full.Defs.Paths.suffixTime
    fun_prop
  have hf : Measurable (fun w : Path =>
      A.indicator (1 : Path → ℝ≥0∞) (prefixPath t w) * B.indicator (1 : Path → ℝ≥0∞) (suffixPath t w)) := by
    simpa only [Function.comp_def, Pi.mul_def, Pi.one_def] using
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).comp hpre.measurable).mul
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).comp hsuf.measurable)
  let K (u : SFLean.Full.Defs.Paths.Start 1) :=
    ((SFLean.Full.Defs.Paths.euclideanBridge 1 t X u).prod
      (SFLean.Full.Defs.Paths.euclideanBridge 1 t u Y)).map (fun z => (u,z.1,z.2))
  have hK : Measurable K := by
    have heq (u) : K u =
        (SFLean.Full.Defs.Paths.endpointWeight 1 t X u *
          SFLean.Full.Defs.Paths.endpointWeight 1 t u Y) •
          SFLean.Full.W.PATH018.splitKernel 1 t t X Y u :=
      SFLean.Full.W.PATH018.splitKernel_eq 1 t t X Y u
    change Measurable (fun u => K u)
    simp_rw [heq]
    have hw : Measurable (fun u : SFLean.Full.Defs.Paths.Start 1 =>
        SFLean.Full.Defs.Paths.endpointWeight 1 t X u *
          SFLean.Full.Defs.Paths.endpointWeight 1 t u Y) := by
      unfold SFLean.Full.Defs.Paths.endpointWeight SFLean.Full.Defs.Paths.heatDensity
      fun_prop
    exact SFLean.Full.W.PATH018.measurable_weighted_measure hw
      (SFLean.Full.W.PATH018.measurable_splitKernel 1 t t X Y)
  have hinner (u : SFLean.Full.Defs.Paths.Start 1) :
      (∫⁻ z, F z ∂K u) =
        ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (u 0-x)) *
          ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (y-u 0)) *
          bridgeLaw t x (u 0) A * bridgeLaw t (u 0) y B := by
    letI := oneBridge_finite t X u
    letI := oneBridge_finite t u Y
    have hu : u = fun _ => u 0 := by funext i; exact congrArg u (Subsingleton.elim _ _)
    have ha : Measurable (fun z : SFLean.Full.Defs.Paths.ContainerPath 1 =>
        A.indicator (1 : Path → ℝ≥0∞) (oneParticle z)) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).comp continuous_oneParticle.measurable
    have hb : Measurable (fun z : SFLean.Full.Defs.Paths.ContainerPath 1 =>
        B.indicator (1 : Path → ℝ≥0∞) (oneParticle z)) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).comp continuous_oneParticle.measurable
    rw [MeasureTheory.lintegral_map hF (by fun_prop)]
    change (∫⁻ z, A.indicator (1 : Path → ℝ≥0∞) (oneParticle z.1) * B.indicator (1 : Path → ℝ≥0∞) (oneParticle z.2)
      ∂(SFLean.Full.Defs.Paths.euclideanBridge 1 t X u).prod
        (SFLean.Full.Defs.Paths.euclideanBridge 1 t u Y)) = _
    rw [lintegral_prod_mul ha.aemeasurable hb.aemeasurable]
    rw [← lintegral_map (show Measurable (A.indicator (1 : Path → ℝ≥0∞)) from measurable_const.indicator hA) continuous_oneParticle.measurable,
      ← lintegral_map (show Measurable (B.indicator (1 : Path → ℝ≥0∞)) from measurable_const.indicator hB) continuous_oneParticle.measurable]
    rw [hu, one_bridge, one_bridge, bridgeMeasure, bridgeMeasure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_indicator_one hA, lintegral_indicator_one hB]
    simp only [smul_eq_mul]
    exact (mul_mul_mul_comm _ _ _ _).trans (mul_assoc _ _ _).symm
  have hδ : (⟨2*t.val, mul_pos (by norm_num) t.property⟩ : Duration) =
      SFLean.Full.Defs.Paths.addDuration t t := by ext; dsimp [SFLean.Full.Defs.Paths.addDuration]; ring
  calc
    _ = ∫⁻ z, F (SFLean.Full.Defs.Paths.splitEuclidean 1 t t z)
        ∂SFLean.Full.Defs.Paths.euclideanBridge 1
          (SFLean.Full.Defs.Paths.addDuration t t) X Y := by
      rw [hδ, ← one_bridge,
        lintegral_map hf continuous_oneParticle.measurable]
      rfl
    _ = ∫⁻ z, F z ∂(SFLean.Full.Defs.Paths.euclideanBridge 1
        (SFLean.Full.Defs.Paths.addDuration t t) X Y).map
          (SFLean.Full.Defs.Paths.splitEuclidean 1 t t) :=
      (lintegral_map hF (SFLean.Full.W.PATH018.continuous_splitEuclidean 1 t t).measurable).symm
    _ = ∫⁻ u, ∫⁻ z, F z ∂K u ∂SFLean.Full.Defs.Paths.configurationLebesgue 1 := by
      rw [SFLean.Full.W.PATH018.euclidean_split]
      exact Measure.lintegral_bind hK.aemeasurable hF.aemeasurable
    _ = ∫⁻ u : SFLean.Full.Defs.Paths.Start 1,
        ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (u 0-x)) *
          ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (y-u 0)) *
          bridgeLaw t x (u 0) A * bridgeLaw t (u 0) y B
        ∂SFLean.Full.Defs.Paths.configurationLebesgue 1 := lintegral_congr hinner
    _ = _ := by
      letI : SigmaFinite leb := by
        unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
        infer_instance
      have hμ := (measurePreserving_piUnique (fun _ : Fin 1 => leb)).map_eq
      have hg : Measurable (fun u : R3 =>
          ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (u-x)) *
            ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity t (y-u)) *
            bridgeLaw t x u A * bridgeLaw t u y B) := by
        have ha := (Measure.measurable_coe hA).comp ((measurable_bridgeLaw t).comp
          (show Measurable (fun u : R3 => (x,u)) from measurable_const.prodMk measurable_id))
        have hb := (Measure.measurable_coe hB).comp ((measurable_bridgeLaw t).comp
          (show Measurable (fun u : R3 => (u,y)) from measurable_id.prodMk measurable_const))
        exact (((SFLean.Full.W.PATH018.continuous_heatDensity t).measurable.comp
          (by fun_prop)).ennreal_ofReal.mul
          (((SFLean.Full.W.PATH018.continuous_heatDensity t).measurable.comp
            (by fun_prop)).ennreal_ofReal)).mul ha |>.mul hb
      conv_rhs => rw [← hμ]
      exact (lintegral_map hg (MeasurableEquiv.piUnique (fun _ : Fin 1 => R3)).measurable).symm

theorem MidpointFactorizationStatement_holds :
    SFLean.Full.NCRI.Local.MidpointFactorizationStatement := by
  intro p hp E _ i _ j _
  have hm := minusSet_measurable p E i
  have hp' := plusSet_measurable p E j
  calc
    rowKernel p E i j univ = ∫⁻ w, (permitted p E i j).indicator 1 w
        ∂bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) := by
      rw [rowKernel, Measure.restrict_apply_univ, lintegral_indicator_one (permitted_measurable p E i j)]
    _ = ∫⁻ w, (minusSet p E i).indicator 1 (prefixPath p.t w) *
        (plusSet p E j).indicator 1 (suffixPath p.t w)
        ∂bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) := by
      apply lintegral_congr
      intro w
      simp only [indicator_apply, Pi.one_apply, permitted_halves p hp E i j w]
      split_ifs <;> simp_all
    _ = midpointMass p E i j := by
      rw [Local.delta, half_integral_split p.t (E.1.1 i) (E.1.2 j) _ _ hm hp']
      apply lintegral_congr
      intro u
      rw [pPlus_eq_measure]
      rfl

end SFLean.Full.W.LNX044

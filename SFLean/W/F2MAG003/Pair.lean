module

public import SFLean.W.F2MAG003.Coordinates
public import SFLean.Full.Fix2.MAG.Closure
public import SFLean.W.OPW014.GradientSupport
public import SFLean.W.PATH024.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.F2MAG003
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem gasJet_supported (g : Gas) (u : Operators.ContainerJet g.N) (hu : u ∈ gasDomain g) :
    Supported (Operators.ambientLaw g.N) (Operators.containerAllowed g.N (container g) g.exclusion)
      (Operators.scalar u) ∧
    ∀ d, Supported (Operators.ambientLaw g.N)
      (Operators.containerAllowed g.N (container g) g.exclusion) (Operators.gradient u d) := by
  have hs : IsClosed {v : Operators.ContainerJet g.N |
      Supported (Operators.ambientLaw g.N)
        (Operators.containerAllowed g.N (container g) g.exclusion) (Operators.scalar v)} :=
    (SFLean.Full.W.OPW014.isClosed_ae_zero_off (Operators.ambientLaw g.N) 2
      (Operators.containerAllowed g.N (container g) g.exclusion)).preimage
        (PiLp.continuous_apply 2 (fun _ : Option (Paths.Direction g.N) =>
          Operators.ContainerL2 g.N) none)
  refine ⟨closure_minimal (fun v hv => (smoothJet_supported v hv).1) hs hu, ?_⟩
  exact SFLean.Full.W.OPW014.ContainerGradientSupportStatement_holds
    g.N (container g) g.exclusion u hu

theorem chart_pullback (g : Gas) (hg : ValidGas g) (M : Length)
    (offset center field : R3) (mode : Bool) (b R : ℝ)
    (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset)
    (E : Operators.ContainerL2 g.N →L[ℂ] Hilbert (embeddedProblem g M offset center field mode b R))
    (F : Hilbert (embeddedProblem g M offset center field mode b R) →L[ℂ] Operators.ContainerL2 g.N)
    (hEF : ContainerChartMaps g (embeddedProblem g M offset center field mode b R) offset rfl E F)
    (f : Operators.ContainerL2 g.N) :
    ∀ᵐ X ∂(Paths.configurationLebesgue g.N).restrict
        (Paths.containerAllowed g.N g.L g.exclusion g.shape),
      E f (physicalProjection g M offset X) = f (startAmbient X) := by
  have hq := (continuous_physicalProjection g M offset).measurable
  have hlaw := containerNamedLawsV2 named_laws g hg M offset center field mode b R hp he
  have hchart := ae_restrict_of_ae (s := translatedDomain g M offset) (hEF.2.1 f)
  dsimp only [embeddedProblem] at hlaw hchart
  rw [← hlaw] at hchart
  have hchart' := ae_of_ae_map hq.aemeasurable hchart
  have hA := (SFLean.Full.W.PATH013.isOpen_containerAllowed g.N g.L g.exclusion g.shape
    hg.2.2.1).measurableSet
  filter_upwards [hchart', ae_restrict_mem hA] with X hx hX
  have h := hx (physicalProjection_mem g M offset center field mode b R X hX)
  have hinv : (fun i => Paths.representative g.N M (physicalProjection g M offset X) i - offset) = X := by
    rw [embedded_representative g M offset he X hX]
    funext i
    exact add_sub_cancel_right (X i) offset
  change E f (physicalProjection g M offset X) = f (startAmbient
    (fun i => Paths.representative g.N M (physicalProjection g M offset X) i - offset)) at h
  rwa [hinv] at h

theorem startAmbient_setIntegral (g : Gas) (f : Operators.Ambient g.N → ℂ)
    (_hf : IntegrableOn f (Operators.containerAllowed g.N (container g) g.exclusion)
      (Operators.ambientLaw g.N)) :
    (∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      f (startAmbient X) ∂Paths.configurationLebesgue g.N) =
    ∫ X in Operators.containerAllowed g.N (container g) g.exclusion,
      f X ∂Operators.ambientLaw g.N := by
  let e := startAmbientEquiv g.N
  have hpre : e ⁻¹' Operators.containerAllowed g.N (container g) g.exclusion =
      Paths.containerAllowed g.N g.L g.exclusion g.shape := by
    ext X
    exact startAmbient_allowed g X
  have hm := e.restrict_map (Paths.configurationLebesgue g.N)
    (Operators.containerAllowed g.N (container g) g.exclusion)
  rw [hpre] at hm
  change ((Paths.configurationLebesgue g.N).map startAmbient).restrict _ = _ at hm
  rw [(startAmbient_preserving g.N).map_eq] at hm
  rw [hm]
  exact (integral_map_equiv e f).symm

theorem magneticIntegrand_measurable (p : Problem) (hp : Valid p) (u : Jet p) :
    AEStronglyMeasurable (magneticIntegrand p u u) (Operators.torusLaw p.N p.M) := by
  have hc (d : Paths.Direction p.N) : Measurable (fun X => (coefficient p X d : ℂ)) := by
    have hcont : Continuous (fun Y : Paths.Start p.N =>
        (((1/2 : ℝ) * Paths.cross3 p.field (Y d.1 - p.center) d.2 : ℝ) : ℂ)) := by
      unfold Paths.cross3
      fun_prop
    exact hcont.measurable.comp (SFLean.Full.W.PATH024.measurable_representative p.N p.M)
  have hscalar := Lp.aestronglyMeasurable (Operators.scalar u)
  have hd (d : Paths.Direction p.N) :=
    (((Lp.aestronglyMeasurable (Operators.gradient u d)).const_mul (-Complex.I)).sub
      ((hc d).aestronglyMeasurable.mul hscalar))
  convert (Finset.aestronglyMeasurable_sum Finset.univ (fun d _ => (hd d).star.mul (hd d))).add
    (((Complex.continuous_ofReal.measurable.comp hp.2.2.2.1).aestronglyMeasurable.mul
      hscalar.star).mul hscalar) using 1
  ext X
  simp only [magneticIntegrand, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.star_apply, Function.comp_apply]

def physicalPairIntegrand {N : ℕ} (center field : R3) (mode : Bool)
    (u : Operators.ContainerJet N) (X : Operators.Ambient N) : ℂ :=
  containerMagneticIntegrand center field u u X +
    ((if mode then centrifugalPotential center field X * ‖Operators.scalar u X‖ ^ 2
      else 0 : ℝ) : ℂ)

theorem physicalIntegrand_integrable (hang : N20AngularIntegrabilityStatement)
    (hcomp : N20CompletionStatement) (g : Gas) (hg : ValidGas g) (center field : R3)
    (mode : Bool) (u : Operators.ContainerJet g.N) (hu : u ∈ gasDomain g) :
    Integrable (physicalPairIntegrand center field mode u) (Operators.ambientLaw g.N) := by
  have hi := (hang g hg center field u hu u hu).2
  cases mode
  · convert hi using 1
    ext X
    simp [physicalPairIntegrand]
  · exact hi.add ((hcomp hang g hg center field u hu).1.ofReal (𝕜 := ℂ))

theorem potential_scalar_identity (r : ℝ) (z : ℂ) :
    (r : ℂ) * star z * z = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [mul_assoc, h]
  push_cast
  rfl

theorem physicalIntegrand_supported (g : Gas) (center field : R3) (mode : Bool)
    (u : Operators.ContainerJet g.N) (hu : u ∈ gasDomain g) :
    ∀ᵐ X ∂Operators.ambientLaw g.N,
      X ∉ Operators.containerAllowed g.N (container g) g.exclusion →
        physicalPairIntegrand center field mode u X = 0 := by
  obtain ⟨hs, hd⟩ := gasJet_supported g u hu
  filter_upwards [hs, ae_all_iff.mpr hd] with X hX hdX
  intro hout
  simp [physicalPairIntegrand, containerMagneticIntegrand, hX hout, fun d => hdX d hout]

theorem physicalIntegrand_integral (hang : N20AngularIntegrabilityStatement)
    (hcomp : N20CompletionStatement) (g : Gas) (hg : ValidGas g) (center field : R3)
    (mode : Bool) (u : Operators.ContainerJet g.N) (hu : u ∈ gasDomain g) :
    (∫ X, physicalPairIntegrand center field mode u X ∂Operators.ambientLaw g.N).re =
      if mode then rotatingVectorEnergy center field u else containerMagneticEnergy center field u := by
  have hi := (hang g hg center field u hu u hu).2
  cases mode
  · simp only [physicalPairIntegrand, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      add_zero, containerMagneticEnergy, containerMagneticPair]
  · obtain ⟨hv, heq⟩ := hcomp hang g hg center field u hu
    simp only [physicalPairIntegrand, Bool.true_eq, ↓reduceIte]
    erw [integral_add hi (hv.ofReal (𝕜 := ℂ))]
    erw [integral_complex_ofReal, Complex.add_re, Complex.ofReal_re]
    simpa [Operators.multiplicationMoment, hv, containerMagneticEnergy, containerMagneticPair] using heq

theorem embeddedIntegrand_eq (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    (E : Operators.ContainerL2 g.N →L[ℂ] Hilbert (embeddedProblem g M offset center field mode b R))
    (u : Operators.ContainerJet g.N) (X : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape)
    (hs : E (Operators.scalar u) (physicalProjection g M offset X) = Operators.scalar u (startAmbient X))
    (hd : ∀ d, E (Operators.gradient u d) (physicalProjection g M offset X) =
      Operators.gradient u d (startAmbient X)) :
    magneticIntegrand (embeddedProblem g M offset center field mode b R)
      (containerJetTransport g (embeddedProblem g M offset center field mode b R) rfl E u)
      (containerJetTransport g (embeddedProblem g M offset center field mode b R) rfl E u)
      (physicalProjection g M offset X) = physicalPairIntegrand center field mode u (startAmbient X) := by
  let p := embeddedProblem g M offset center field mode b R
  have hrep := embedded_representative g M offset he X hX
  have hpos (i : Fin g.N) : Operators.position (startAmbient X) i = X i := by
    apply PiLp.ext
    intro c
    rfl
  have hcoeff (d : Paths.Direction g.N) :
      coefficient p (physicalProjection g M offset X) d =
        containerCoefficient center field (startAmbient X) d := by
    change (1/2 : ℝ) * Paths.cross3 field
      (Paths.representative g.N M (physicalProjection g M offset X) d.1 - (center + offset)) d.2 = _
    rw [hrep]
    simp only [translatedStart, add_sub_add_right_eq_sub, containerCoefficient, hpos]
  have hinv : (fun i => Paths.representative g.N M (physicalProjection g M offset X) i - offset) = X := by
    rw [hrep]
    funext i
    exact add_sub_cancel_right (X i) offset
  have hpot : p.potential (physicalProjection g M offset X) =
      if mode then centrifugalPotential center field (startAmbient X) else 0 := by
    change (if mode then centrifugalPotential center field (startAmbient
      (fun i => Paths.representative g.N M (physicalProjection g M offset X) i - offset)) else 0) = _
    rw [hinv]
  change (∑ d : Paths.Direction g.N,
      star (-Complex.I * E (Operators.gradient u d) (physicalProjection g M offset X) -
        (coefficient p (physicalProjection g M offset X) d : ℂ) *
          E (Operators.scalar u) (physicalProjection g M offset X)) *
      (-Complex.I * E (Operators.gradient u d) (physicalProjection g M offset X) -
        (coefficient p (physicalProjection g M offset X) d : ℂ) *
          E (Operators.scalar u) (physicalProjection g M offset X))) +
      (p.potential (physicalProjection g M offset X) : ℂ) *
        star (E (Operators.scalar u) (physicalProjection g M offset X)) *
        E (Operators.scalar u) (physicalProjection g M offset X) = _
  simp_rw [hs, hd, hcoeff, hpot]
  unfold physicalPairIntegrand containerMagneticIntegrand
  congr 1
  cases mode <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    Complex.ofReal_zero, zero_mul, potential_scalar_identity]

theorem N19ContainerPairStatementV2_holds : SFLean.Full.Fix2.MAG.N19ContainerPairStatementV2 := by
  intro hang hcomp g hg M offset center field mode b R p hp he E F hEF _hclosure u hu
  let v := containerJetTransport g p rfl E u
  let A := Paths.containerAllowed g.N g.L g.exclusion g.shape
  have hphysical := physicalIntegrand_integrable hang hcomp g hg center field mode u hu
  have hA : MeasurableSet A :=
    (SFLean.Full.W.PATH013.isOpen_containerAllowed g.N g.L g.exclusion g.shape hg.2.2.1).measurableSet
  have hzero : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      X ∉ p.domain → magneticIntegrand p v v X = 0 := by
    have hs := hEF.2.2 (Operators.scalar u)
    have hd := ae_all_iff.mpr (fun d : Paths.Direction g.N => hEF.2.2 (Operators.gradient u d))
    filter_upwards [hs, hd] with X hX hdX
    intro hout
    change (∑ d : Paths.Direction g.N,
      star (-Complex.I * E (Operators.gradient u d) X - (coefficient p X d : ℂ) * E (Operators.scalar u) X) *
        (-Complex.I * E (Operators.gradient u d) X - (coefficient p X d : ℂ) * E (Operators.scalar u) X)) +
      (p.potential X : ℂ) * star (E (Operators.scalar u) X) * E (Operators.scalar u) X = 0
    simp [hX hout, fun d => hdX d hout]
  have hscalar := chart_pullback g hg M offset center field mode b R hp he E F hEF (Operators.scalar u)
  have hgrad := ae_all_iff.mpr (fun d : Paths.Direction g.N =>
    chart_pullback g hg M offset center field mode b R hp he E F hEF (Operators.gradient u d))
  have hpull : (fun X => magneticIntegrand p v v (physicalProjection g M offset X)) =ᵐ[
      (Paths.configurationLebesgue g.N).restrict A]
      (fun X => physicalPairIntegrand center field mode u (startAmbient X)) := by
    filter_upwards [hscalar, hgrad, ae_restrict_mem hA] with X hs hd hX
    exact embeddedIntegrand_eq g M offset center field mode b R he E u X hX hs hd
  have hq := (continuous_physicalProjection g M offset).measurable
  have hlaw := containerNamedLawsV2 named_laws g hg M offset center field mode b R hp he
  have hm : AEStronglyMeasurable (magneticIntegrand p v v)
      (((Paths.configurationLebesgue g.N).restrict A).map (physicalProjection g M offset)) := by
    rw [hlaw]
    exact (magneticIntegrand_measurable p hp v).restrict
  have heq : magneticPair p v v =
      ∫ X, physicalPairIntegrand center field mode u X ∂Operators.ambientLaw g.N := calc
    magneticPair p v v = ∫ X in p.domain, magneticIntegrand p v v X ∂Operators.torusLaw p.N p.M :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
    _ = ∫ X in A, magneticIntegrand p v v (physicalProjection g M offset X)
        ∂Paths.configurationLebesgue g.N := by
      rw [← hlaw]
      exact integral_map hq.aemeasurable hm
    _ = ∫ X in A, physicalPairIntegrand center field mode u (startAmbient X)
        ∂Paths.configurationLebesgue g.N := integral_congr_ae hpull
    _ = ∫ X in Operators.containerAllowed g.N (container g) g.exclusion,
        physicalPairIntegrand center field mode u X ∂Operators.ambientLaw g.N :=
      startAmbient_setIntegral g _ hphysical.integrableOn
    _ = ∫ X, physicalPairIntegrand center field mode u X ∂Operators.ambientLaw g.N :=
      setIntegral_eq_integral_of_ae_compl_eq_zero (physicalIntegrand_supported g center field mode u hu)
  rw [heq]
  exact physicalIntegrand_integral hang hcomp g hg center field mode u hu

end SFLean.Full.W.F2MAG003

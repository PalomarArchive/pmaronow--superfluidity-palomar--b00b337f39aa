module

public import SFLean.Full.Response.PathTraceNodes
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH025.KernelBorel

@[expose] public section

/-! Named-law translations, kernel support, and the finite L² overlap identity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WRX023
open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

attribute [local irreducible] Paths.euclideanBridge Paths.torusBridge Paths.killedKernel
  Paths.symmetrizedKernel Winding.halfKernel

theorem torusLaw_finite (hlaw : NamedTorusLawAgreementStatement) (N : ℕ) (L : Length) :
    IsFiniteMeasure (torusLaw N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [hlaw N L, PATH028.torusLebesgue_eq_pi]
  infer_instance

theorem translation_preserving (hlaw : NamedTorusLawAgreementStatement)
    (N : ℕ) (L : Length) (v : R3) :
    MeasurePreserving (Paths.translate N L v) (torusLaw N L) (torusLaw N L) := by
  rw [hlaw N L]
  exact PATH028.translate_preserving N L v

def kernelTranslation (hlaw : NamedTorusLawAgreementStatement) (N : ℕ) (L : Length)
    (v : R3) : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)) →L[ℂ]
      Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)) := by
  letI := torusLaw_finite hlaw N L
  exact (Lp.compMeasurePreservingₗᵢ ℂ _
    ((MeasurePreserving.id (torusLaw N L)).prod
      (translation_preserving hlaw N L v))).toContinuousLinearMap

theorem kernelTranslation_ae (hlaw : NamedTorusLawAgreementStatement) (N : ℕ)
    (L : Length) (v : R3) (K : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L))) :
    (fun z => kernelTranslation hlaw N L v K z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
      fun z => K (z.1, Paths.translate N L v z.2) := by
  let := torusLaw_finite hlaw N L
  exact Lp.coeFn_compMeasurePreserving K
    ((MeasurePreserving.id (torusLaw N L)).prod (translation_preserving hlaw N L v))

theorem halfKernel_measurable (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration) :
    Measurable (fun z : Configuration N L × Configuration N L =>
      Winding.halfKernel N L a β z.1 z.2) := by
  unfold Winding.halfKernel Paths.symmetrizedKernel
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro π _
  have hp : Measurable (fun z : Configuration N L × Configuration N L =>
      (z.1, fun i => z.2 (π i))) := by fun_prop
  exact (PATH025.measurable_killedKernel PATH008.EuclideanKernelMeasurableStatement_holds
    N L a (Paths.halfDuration β)
    (PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet).comp hp

theorem halfKernel_zero_left (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X Y : Configuration N L) (hX : X ∉ Paths.allowed N L a) :
    Winding.halfKernel N L a β X Y = 0 := by
  have hk (Z : Configuration N L) :
      Paths.killedKernel N L a (Paths.halfDuration β) X Z = 0 := by
    unfold Paths.killedKernel
    apply PATH024.torusBridge_zero_outside Paths.OAIBridge.euclidean_endpoint
      PATH013.DomainMeasurableStatement_holds
    simpa only [PATH012.project_representative] using hX
  simp only [Winding.halfKernel, Paths.symmetrizedKernel, hk,
    Finset.sum_const_zero, mul_zero]

theorem halfKernel_zero_right (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X Y : Configuration N L) (hY : Y ∉ Paths.allowed N L a) :
    Winding.halfKernel N L a β X Y = 0 := by
  have hk (π : Equiv.Perm (Fin N)) :
      Paths.killedKernel N L a (Paths.halfDuration β) X (fun i => Y (π i)) = 0 := by
    apply PATH012.killedKernel_zero_of_endpoint PATH013.DomainMeasurableStatement_holds
    intro hπ
    apply hY
    intro i j hij
    simpa only [Equiv.apply_symm_apply] using
      hπ (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  simp only [Winding.halfKernel, Paths.symmetrizedKernel, hk,
    Finset.sum_const_zero, mul_zero]

theorem overlap_full (hlaw : NamedTorusLawAgreementStatement) (N : ℕ) (L : Length)
    (a : ℝ) (β : Paths.Duration) (hf : Winding.OverlapFactorization N L a β) (v : R3) :
    Paths.overlap N L a β v =
      ∫⁻ z : Configuration N L × Configuration N L,
        Winding.halfKernel N L a β z.1 z.2 *
          Winding.halfKernel N L a β z.1 (Paths.translate N L v z.2)
        ∂(torusLaw N L).prod (torusLaw N L) := by
  let := torusLaw_finite hlaw N L
  let f := fun z : Configuration N L × Configuration N L =>
    Winding.halfKernel N L a β z.1 z.2 *
      Winding.halfKernel N L a β z.1 (Paths.translate N L v z.2)
  have hm : Measurable f := (halfKernel_measurable N L a β).mul
    ((halfKernel_measurable N L a β).comp
      (measurable_fst.prodMk ((PATH028.continuous_translate N L v).measurable.comp
        measurable_snd)))
  have hsupport : Function.support f ⊆ Paths.allowed N L a ×ˢ Paths.allowed N L a := by
    intro z hz
    constructor
    · by_contra hx
      exact hz (by simp only [f, halfKernel_zero_left N L a β _ _ hx, zero_mul])
    · by_contra hy
      exact hz (by simp only [f, halfKernel_zero_right N L a β _ _ hy, zero_mul])
  rw [hf.1 v, ← hlaw N L]
  change (∫⁻ X in Paths.allowed N L a, ∫⁻ Y in Paths.allowed N L a,
    f (X, Y) ∂torusLaw N L ∂torusLaw N L) =
      ∫⁻ z, f z ∂(torusLaw N L).prod (torusLaw N L)
  rw [← lintegral_prod _ hm.aemeasurable, Measure.prod_restrict]
  exact setLIntegral_eq_of_support_subset hsupport

theorem overlap_inner (hlaw : NamedTorusLawAgreementStatement) (N : ℕ) (L : Length)
    (a : ℝ) (β : Paths.Duration) (hf : Winding.OverlapFactorization N L a β)
    (hL2 : HalfKernelL2 N L a β)
    (K : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)))
    (hK : (fun z => K z) =ᵐ[(torusLaw N L).prod (torusLaw N L)] fun z =>
      ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ)) (v : R3) :
    Paths.overlap N L a β v ≠ ⊤ ∧
      inner ℂ (kernelTranslation hlaw N L v K) K =
        ((Paths.overlap N L a β v).toReal : ℂ) := by
  let := torusLaw_finite hlaw N L
  let μ := (torusLaw N L).prod (torusLaw N L)
  let τ := fun z : Configuration N L × Configuration N L =>
    (z.1, Paths.translate N L v z.2)
  let f := fun z : Configuration N L × Configuration N L =>
    Winding.halfKernel N L a β z.1 z.2 *
      Winding.halfKernel N L a β z.1 (Paths.translate N L v z.2)
  have hp : MeasurePreserving τ μ μ :=
    (MeasurePreserving.id (torusLaw N L)).prod (translation_preserving hlaw N L v)
  have hm : Measurable f := (halfKernel_measurable N L a β).mul
    ((halfKernel_measurable N L a β).comp hp.measurable)
  have ht : (fun z => kernelTranslation hlaw N L v K z) =ᵐ[μ]
      fun z => ((Winding.halfKernel N L a β z.1 (Paths.translate N L v z.2)).toReal : ℂ) :=
    (kernelTranslation_ae hlaw N L v K).trans (hp.quasiMeasurePreserving.ae_eq_comp hK)
  have hinner : (fun z => inner ℂ (kernelTranslation hlaw N L v K z) (K z)) =ᵐ[μ]
      fun z => ((f z).toReal : ℂ) := by
    filter_upwards [ht, hK] with z hz hz'
    simp [hz, hz', RCLike.inner_apply, f, ENNReal.toReal_mul]
  have hiC : Integrable (fun z => ((f z).toReal : ℂ)) μ :=
    (L2.integrable_inner (kernelTranslation hlaw N L v K) K).congr hinner
  have hi : Integrable (fun z => (f z).toReal) μ := by simpa using hiC.re
  have htop : ∀ᵐ z ∂μ, f z ≠ ⊤ := by
    filter_upwards [hL2.1, hp.quasiMeasurePreserving.ae hL2.1] with z hz hz'
    exact ENNReal.mul_ne_top hz hz'
  have hfull := overlap_full hlaw N L a β hf v
  constructor
  · rw [hfull]
    exact (integrable_toReal_iff hm.aemeasurable htop).mp hi
  · rw [L2.inner_def, integral_congr_ae hinner, integral_complex_ofReal,
      integral_toReal hm.aemeasurable (htop.mono fun _ hz => lt_top_iff_ne_top.mpr hz)]
    exact congrArg (fun t : ℝ≥0∞ => (t.toReal : ℂ)) hfull.symm

end SFLean.Full.W.WRX023

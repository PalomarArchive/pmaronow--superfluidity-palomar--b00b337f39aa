module

public import SFLean.W.RESID307.Transfer

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.RESID307
open SFLean.Full.Operators (FormJet HasCompactFormEmbedding)
open SFLean.Full.Thermal.Energy

theorem continuous_memLp_cube {N : ℕ} (c : Point) (l : ℝ)
    {f : Config N → ℂ} (hf : Continuous f) : MemLp f 2 (cubeLaw N c l) := by
  have : IsFiniteMeasureOnCompacts (configLaw (.container univ) N) := by
    unfold configLaw pointLaw euclideanLaw realLaw
    infer_instance
  rw [THW002.cubeLaw_restrict]
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact
    (THW002.configCube_compact N c l)

section Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {N : ℕ} {c : Point} {l : ℝ}
  (e : Config N ≃L[ℝ] E) (ν : Measure E)
  (he : MeasurePreserving e (cubeLaw N c l) ν)

include e he in
theorem continuous_memLp_chart {f : E → ℂ} (hf : Continuous f) : MemLp f 2 ν := by
  have hm := (continuous_memLp_cube c l (hf.comp e.continuous)).comp_measurePreserving
    (he.symm e.toHomeomorph.toMeasurableEquiv)
  change MemLp (fun x => f (e (e.symm x))) 2 ν at hm
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hm

def chartScalar (S : Set E) (hS : MeasurableSet S) :
    Lp ℂ 2 (ν.restrict S) →ₗᵢ[ℂ] CubeScalar N c l :=
  (Lp.compMeasurePreservingₗᵢ ℂ e he).comp
    (Challenge.V2.L2Correspondence.zeroExtensionIsometry ν S hS)

omit [BorelSpace E] in
theorem chartScalar_toLp (S : Set E) (hS : MeasurableSet S)
    {f F : E → ℂ} (hf : MemLp f 2 (ν.restrict S)) (hF : MemLp F 2 ν)
    (heq : f =ᵐ[ν.restrict S] F) (hzero : ∀ᵐ x ∂ν, x ∉ S → F x = 0) :
    chartScalar e ν he S hS (hf.toLp f) =
      (hF.comp_measurePreserving he).toLp (F ∘ e) := by
  change Lp.compMeasurePreserving e he
    (Challenge.V2.L2Correspondence.zeroExtensionIsometry ν S hS (hf.toLp f)) = _
  rw [zeroExtension_toLp ν S hS hf hF heq hzero]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem chartDerivative {F : E → ℂ} (hF : ContDiff ℝ ∞ F)
    (p : Direction N) (x : Config N) :
    derivative N (F ∘ e) p x =
      fderiv ℝ F (e x) (e (Pi.single p.1 (Pi.single p.2 1))) := by
  have h := ((hF.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv
  unfold derivative
  rw [h]
  rfl

theorem chartJet_mem_cube
    (S U : Set E) (hS : MeasurableSet S) (hU : IsOpen U)
    (hae : ∀ᵐ x ∂ν, x ∈ U) (q : E → E) (hq : ∀ x ∈ U, q x = x)
    (f : E → ℂ) (hs : ContDiff ℝ ∞ (f ∘ q)) (hsupp : tsupport f ⊆ S)
    (hf : MemLp f 2 (ν.restrict S))
    (hd : ∀ p : Direction N, MemLp
      (fun x => fderiv ℝ (f ∘ q) x (e (Pi.single p.1 (Pi.single p.2 1))))
      2 (ν.restrict S)) :
    cubeJetMap (chartScalar e ν he S hS)
      (WithLp.toLp 2 (fun p : Option (Direction N) => match p with
        | none => hf.toLp f
        | some p => (hd p).toLp _)) ∈ cubeH1 N c l := by
  let F := f ∘ q
  let dF := fun (p : Direction N) (x : E) =>
    fderiv ℝ F x (e (Pi.single p.1 (Pi.single p.2 1)))
  have hF : MemLp F 2 ν := continuous_memLp_chart e ν he hs.continuous
  have hDF (p : Direction N) : MemLp (dF p) 2 ν :=
    continuous_memLp_chart e ν he
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hfeq : f =ᵐ[ν.restrict S] F := by
    filter_upwards [ae_restrict_of_ae hae] with x hx
    simp only [F, Function.comp_apply, hq x hx]
  have hfzero : ∀ᵐ x ∂ν, x ∉ S → F x = 0 := by
    filter_upwards [hae] with x hx hxs
    change f (q x) = 0
    rw [hq x hx]
    exact image_eq_zero_of_notMem_tsupport (fun ht => hxs (hsupp ht))
  have hdzero (p : Direction N) : ∀ᵐ x ∂ν, x ∉ S → dF p x = 0 := by
    filter_upwards [hae] with x hx hxs
    have heq : F =ᶠ[𝓝 x] f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp only [F, Function.comp_apply, hq y hy]
    change fderiv ℝ F x _ = 0
    rw [heq.fderiv_eq, fderiv_of_notMem_tsupport ℝ (fun ht => hxs (hsupp ht))]
    rfl
  have hval := chartScalar_toLp e ν he S hS hf hF hfeq hfzero
  have hder (p : Direction N) := chartScalar_toLp e ν he S hS (hd p)
    (hDF p) (Eventually.of_forall fun _ => rfl) (hdzero p)
  have hg (p : Direction N) : MemLp (derivative N (F ∘ e) p) 2 (cubeLaw N c l) := by
    have hdEq : derivative N (F ∘ e) p = dF p ∘ e := funext (chartDerivative e hs p)
    rw [hdEq]
    exact (hDF p).comp_measurePreserving he
  apply subset_closure
  refine ⟨F ∘ e, hs.comp e.contDiff, hF.comp_measurePreserving he, hg, ?_⟩
  apply Prod.ext
  · exact hval
  · funext p
    change chartScalar e ν he S hS ((hd p).toLp _) = _
    rw [hder p]
    exact MemLp.toLp_congr ((hDF p).comp_measurePreserving he) (hg p)
      (Eventually.of_forall fun x => (chartDerivative e hs p x).symm)

end Chart
end SFLean.Full.W.RESID307

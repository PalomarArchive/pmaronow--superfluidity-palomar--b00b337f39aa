module

public import SFLean.W.HFKA06.PeriodicCore
public import SFLean.W.HFKA06.KernelIntegrability
public import OAI.Analysis.HardSphere.Cutoffs.Regularize

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19S

open Operators Contrib.BHYP

def modulusLp {X : Type} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  OAI.HardSphere.modulus_lipschitz.compLp (by simp) f

theorem coe_modulusLp {X : Type} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) :
    modulusLp μ f =ᵐ[μ] fun x => (‖f x‖ : ℂ) :=
  OAI.HardSphere.modulus_lipschitz.coeFn_compLp (by simp) f

theorem norm_modulusLp {X : Type} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) :
    ‖modulusLp μ f‖ = ‖f‖ := by
  have he : ∀ᵐ x ∂μ, ‖modulusLp μ f x‖ = ‖f x‖ := by
    filter_upwards [coe_modulusLp μ f] with x hx
    simp [hx]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ hx => hx.ge))

theorem continuous_modulusLp {X : Type} [MeasurableSpace X] (μ : Measure X) :
    Continuous (modulusLp μ) :=
  OAI.HardSphere.modulus_lipschitz.continuous_compLp (by simp)

theorem regularizationLp_tendsto {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : Lp ℂ 2 μ) :
    Tendsto (fun n => (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
      (OAI.HardSphere.regularizationScale_pos n)).lipschitz.compLp
        (OAI.HardSphere.regularization _ (OAI.HardSphere.regularizationScale_pos n)).zero u)
      atTop (𝓝 (modulusLp μ u)) := by
  have he (f : ℂ → ℂ) (hf : LipschitzWith 1 f) (h0 : f 0 = 0) :
      hf.compLp h0 u = (hf.comp_memLp h0 (Lp.memLp u)).toLp (f ∘ u) := by
    apply Lp.ext
    exact (hf.coeFn_compLp h0 u).trans (MemLp.coeFn_toLp _).symm
  simp only [modulusLp, he]
  apply OAI.L2Contraction.tendsto_toLp_of_domination _ _ (Lp.memLp u)
  · intro n
    apply Eventually.of_forall
    intro x
    have h := (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
      (OAI.HardSphere.regularizationScale_pos n)).lipschitz.norm_sub_le (u x) 0
    simpa only [OAI.HardSphere.SmoothContraction.zero, sub_zero, NNReal.coe_one, one_mul,
      Function.comp_apply] using h
  · exact Eventually.of_forall fun x => OAI.ComplexRegularization.tendsto_regularize
      (u x) OAI.HardSphere.tendsto_regularizationScale

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

omit [Fintype ι] [DecidableEq ι] in
theorem periodicProject_representative (x : Periodic ι L) :
    periodicProject ι L (periodicRepresentative ι L x) = x := by
  funext i
  exact (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0).symm_apply_apply (x i)

theorem periodicDerivative_comp (R : OAI.HardSphere.SmoothContraction)
    (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => f (periodicProject ι L x)))
    (i : ι) (x : Periodic ι L) :
    periodicDerivative ι L (R.toFun ∘ f) i x =
      fderiv ℝ R.toFun (f x) (periodicDerivative ι L f i x) := by
  unfold periodicDerivative
  rw [show (fun y => (R.toFun ∘ f) (periodicProject ι L y)) =
    R.toFun ∘ (fun y => f (periodicProject ι L y)) from rfl]
  rw [fderiv_comp _ (R.smooth.differentiable (by simp)).differentiableAt
    (hf.differentiable (by simp)).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, periodicProject_representative]

theorem smoothScalar_contraction_mem (G : Set (Periodic ι L))
    (R : OAI.HardSphere.SmoothContraction)
    (u : FormJet (PeriodicL2 ι L) ι) (hu : u ∈ periodicSmoothJets ι L G) :
    R.lipschitz.compLp R.zero (scalar u) ∈ physicalSpace (periodicFormDomain ι L G) := by
  rcases hu with ⟨f, hf, hc, hs, hm, hd, rfl⟩
  have hRm : MemLp (R.toFun ∘ f) 2 (periodicLaw ι L) := R.lipschitz.comp_memLp R.zero hm
  have hRd (i : ι) : MemLp (periodicDerivative ι L (R.toFun ∘ f) i) 2 (periodicLaw ι L) := by
    rw [funext (periodicDerivative_comp ι L R f hf i)]
    have hcoeff := R.derivative_continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable
    apply (hd i).of_le
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcoeff.prodMk (hd i).aestronglyMeasurable))
    exact Eventually.of_forall fun x =>
      (fderiv ℝ R.toFun (f x)).le_opNorm _ |>.trans (by
        nlinarith [R.derivative_le (f x), norm_nonneg (periodicDerivative ι L f i x)])
  have hj : makeJet (hRm.toLp (R.toFun ∘ f)) (fun i => (hRd i).toLp _) ∈
      periodicSmoothJets ι L G :=
    ⟨R.toFun ∘ f, R.smooth.comp hf, hc.comp_left R.zero,
      (tsupport_comp_subset R.zero f).trans hs, hRm, hRd, rfl⟩
  have heq : R.lipschitz.compLp R.zero (scalar (makeJet (hm.toLp f) (fun i => (hd i).toLp _))) =
      hRm.toLp (R.toFun ∘ f) := by
    apply Lp.ext
    filter_upwards [R.lipschitz.coeFn_compLp R.zero (hm.toLp f), hm.coeFn_toLp,
      hRm.coeFn_toLp] with x hR hx hy
    exact hR.trans (by simp only [Function.comp_apply] at *; rw [hx, hy])
  rw [heq]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨_, subset_closure hj, rfl⟩)

theorem smoothScalar_modulus_mem (G : Set (Periodic ι L))
    (u : FormJet (PeriodicL2 ι L) ι) (hu : u ∈ periodicSmoothJets ι L G) :
    modulusLp (periodicLaw ι L) (scalar u) ∈ physicalSpace (periodicFormDomain ι L G) := by
  let := HFKA06.periodicLaw_finite ι L
  let R (n : ℕ) := OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
    (OAI.HardSphere.regularizationScale_pos n)
  have ht : Tendsto (fun n => (R n).lipschitz.compLp (R n).zero (scalar u)) atTop
      (𝓝 (modulusLp (periodicLaw ι L) (scalar u))) :=
    regularizationLp_tendsto (periodicLaw ι L) (scalar u)
  exact (show IsClosed (physicalSpace (periodicFormDomain ι L G) : Set (PeriodicL2 ι L))
    from isClosed_closure).mem_of_tendsto ht
    (Eventually.of_forall fun n => smoothScalar_contraction_mem ι L G (R n) u hu)

theorem physicalSpace_eq_smoothScalarClosure (G : Set (Periodic ι L)) :
    (physicalSpace (periodicFormDomain ι L G) : Set (PeriodicL2 ι L)) =
      closure (scalar '' periodicSmoothJets ι L G) := by
  let S := (HFKA06.periodicSmoothSubmodule ι L G).map
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).toLinearMap
  apply Set.Subset.antisymm
  · have hs : Submodule.span ℂ (scalar '' periodicFormDomain ι L G) ≤ S.topologicalClosure := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      exact image_closure_subset_closure_image
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous
        ⟨u, hu, rfl⟩
    exact closure_minimal hs isClosed_closure
  · apply closure_minimal ?_ isClosed_closure
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, subset_closure hu, rfl⟩)

theorem physical_modulus_mem (G : Set (Periodic ι L))
    (f : physicalSpace (periodicFormDomain ι L G)) :
    modulusLp (periodicLaw ι L) (f : PeriodicL2 ι L) ∈ physicalSpace (periodicFormDomain ι L G) := by
  have hc : IsClosed {f : PeriodicL2 ι L |
      modulusLp (periodicLaw ι L) f ∈ physicalSpace (periodicFormDomain ι L G)} :=
    (show IsClosed (physicalSpace (periodicFormDomain ι L G) : Set (PeriodicL2 ι L))
      from isClosed_closure).preimage (continuous_modulusLp (periodicLaw ι L))
  have hs : scalar '' periodicSmoothJets ι L G ⊆ {f : PeriodicL2 ι L |
      modulusLp (periodicLaw ι L) f ∈ physicalSpace (periodicFormDomain ι L G)} := by
    rintro _ ⟨u, hu, rfl⟩
    exact smoothScalar_modulus_mem ι L G u hu
  exact closure_minimal hs hc (by
    rw [← physicalSpace_eq_smoothScalarClosure ι L G]
    exact f.property)

end SFLean.Full.W.UFK19S

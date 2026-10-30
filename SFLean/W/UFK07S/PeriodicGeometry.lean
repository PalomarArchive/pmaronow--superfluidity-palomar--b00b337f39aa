module

public import SFLean.W.HFKA06.KernelIntegrability
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

theorem project_representative (x : Periodic ι L) :
    periodicProject ι L (periodicRepresentative ι L x) = x := by
  funext i
  exact AddCircle.coe_equivIco

theorem project_add (x y : ι → ℝ) :
    periodicProject ι L (x + y) = periodicProject ι L x + periodicProject ι L y := by
  funext i
  exact map_add (QuotientAddGroup.mk' _) _ _

theorem project_sub (x y : ι → ℝ) :
    periodicProject ι L (x - y) = periodicProject ι L x - periodicProject ι L y := by
  funext i
  exact map_sub (QuotientAddGroup.mk' _) _ _

theorem project_quotient : Topology.IsQuotientMap (periodicProject ι L) := by
  have hs : Function.Surjective (fun t : ℝ => (t : AddCircle L.val)) := by
    intro x
    exact ⟨(AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 x).val,
      AddCircle.coe_equivIco⟩
  exact (IsOpenMap.piMap (fun _ : ι => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => hs)).isQuotientMap
      (by exact continuous_pi fun i =>
        (AddCircle.continuous_mk' L.val).comp (continuous_apply i))
      (fun x => ⟨periodicRepresentative ι L x, project_representative x⟩)

theorem continuous_of_lift {E : Type*} [TopologicalSpace E] {f : Periodic ι L → E}
    (hf : Continuous (fun x : ι → ℝ => f (periodicProject ι L x))) : Continuous f :=
  project_quotient.continuous_iff.mpr hf

theorem fderiv_lift_eq (f : Periodic ι L → ℂ) {x y : ι → ℝ}
    (hxy : periodicProject ι L x = periodicProject ι L y) :
    fderiv ℝ (fun z => f (periodicProject ι L z)) x =
      fderiv ℝ (fun z => f (periodicProject ι L z)) y := by
  have he : (fun z => f (periodicProject ι L (z + (x-y)))) =
      (fun z => f (periodicProject ι L z)) := by
    funext z
    rw [project_add, project_sub, hxy, sub_self, add_zero]
  have h := congrArg (fun g : (ι → ℝ) → ℂ => fderiv ℝ g y) he
  have ht := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun z => f (periodicProject ι L z)) (x := y) (x-y)
  rw [ht] at h
  simpa only [show y + (x-y) = x by abel] using h

theorem derivative_project (f : Periodic ι L → ℂ) (i : ι) (x : ι → ℝ) :
    periodicDerivative ι L f i (periodicProject ι L x) =
      fderiv ℝ (fun y => f (periodicProject ι L y)) x (Pi.single i 1) := by
  unfold periodicDerivative
  rw [fderiv_lift_eq f (project_representative (periodicProject ι L x))]

theorem continuous_derivative {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun x : ι → ℝ => f (periodicProject ι L x))) (i : ι) :
    Continuous (periodicDerivative ι L f i) := by
  apply continuous_of_lift
  simp_rw [derivative_project]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem smooth_scalar_mem {G : Set (Periodic ι L)} {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun x : ι → ℝ => f (periodicProject ι L x)))
    (hs : tsupport f ⊆ G) (hm : MemLp f 2 (periodicLaw ι L)) :
    hm.toLp f ∈ physicalSpace (periodicFormDomain ι L G) := by
  letI := HFKA06.periodicLaw_finite ι L
  have hd : ∀ i, MemLp (periodicDerivative ι L f i) 2 (periodicLaw ι L) := fun i =>
    (continuous_derivative hf i).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨makeJet (hm.toLp f) (fun i => (hd i).toLp _), subset_closure ?_, rfl⟩
  exact ⟨f, hf, HasCompactSupport.of_compactSpace _, hs, hm, hd, rfl⟩

end SFLean.Full.W.UFK07S

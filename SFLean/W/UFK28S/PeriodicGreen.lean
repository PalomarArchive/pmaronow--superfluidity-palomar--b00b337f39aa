module

public import SFLean.W.UFK29.PeriodicCoreClosabilityProof

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28S

open Operators Contrib.BHYP HFKA06 UFK29

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem periodicDerivative_project (f : Periodic ι L → ℂ) (i : ι) (x : ι → ℝ) :
    periodicDerivative ι L f i (periodicProject ι L x) =
      fderiv ℝ (fun z => f (periodicProject ι L z)) x (Pi.single i 1) := by
  unfold periodicDerivative
  apply congrArg (fun A : (ι → ℝ) →L[ℝ] ℂ => A (Pi.single i 1))
  exact liftFDeriv_eq (ι := ι) (L := L) (f := f) _ _
    (periodicProject_representative ι L (periodicProject ι L x))

theorem periodicDerivative_smooth {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) (i : ι) :
    ContDiff ℝ ∞ (fun z => periodicDerivative ι L f i (periodicProject ι L z)) := by
  simp_rw [periodicDerivative_project]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [Fintype ι] [DecidableEq ι] in
theorem periodicProject_quotient :
    IsOpenQuotientMap (periodicProject ι L) := by
  exact IsOpenQuotientMap.piMap fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk

omit [DecidableEq ι] in
theorem periodic_smooth_continuous {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) : Continuous f := by
  exact (periodicProject_quotient ι L).continuous_comp_iff.mp hf.continuous

omit [DecidableEq ι] in
theorem periodic_smooth_memLp {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    MemLp f 2 (periodicLaw ι L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  exact (periodic_smooth_continuous ι L hf).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)

theorem periodicDerivative_star (f : Periodic ι L → ℂ) (i : ι) :
    periodicDerivative ι L (fun x => star (f x)) i =
      fun x => star (periodicDerivative ι L f i x) := by
  funext x
  change (fderiv ℝ (fun y => star (f (periodicProject ι L y)))
    (periodicRepresentative ι L x)) (Pi.single i 1) =
      star ((fderiv ℝ (fun y => f (periodicProject ι L y))
        (periodicRepresentative ι L x)) (Pi.single i 1))
  rw [fderiv_star]
  rfl

omit [DecidableEq ι] in
theorem periodic_smooth_star {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    ContDiff ℝ ∞ (fun z => star (f (periodicProject ι L z))) := by
  exact Complex.conjCLE.contDiff.comp hf

omit [DecidableEq ι] in
theorem inner_toLp {f g : Periodic ι L → ℂ}
    (hf : MemLp f 2 (periodicLaw ι L)) (hg : MemLp g 2 (periodicLaw ι L)) :
    inner ℂ (hf.toLp f) (hg.toLp g) =
      ∫ x, star (f x) * g x ∂periodicLaw ι L := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

theorem periodic_smooth_integration_by_parts {f g : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hg : ContDiff ℝ ∞ (fun z => g (periodicProject ι L z))) (i : ι)
    (hfm : MemLp f 2 (periodicLaw ι L)) (hgm : MemLp g 2 (periodicLaw ι L))
    (hdf : MemLp (periodicDerivative ι L f i) 2 (periodicLaw ι L))
    (hdg : MemLp (periodicDerivative ι L g i) 2 (periodicLaw ι L)) :
    inner ℂ (hdf.toLp _) (hgm.toLp _) +
      inner ℂ (hfm.toLp _) (hdg.toLp _) = 0 := by
  have hsf := periodic_smooth_star ι L hf
  have hzero := periodicDerivative_integral_zero ι L
    (f := (fun x => star (f x)) * g) (hsf.mul hg) i
  rw [periodicDerivative_mul ι L hsf hg] at hzero
  change (∫ x, periodicDerivative ι L (fun x => star (f x)) i x * g x +
    star (f x) * periodicDerivative ι L g i x ∂periodicLaw ι L) = 0 at hzero
  simp_rw [periodicDerivative_star] at hzero
  rw [inner_toLp ι L hdf hgm, inner_toLp ι L hfm hdg]
  exact (integral_add (hdf.star.integrable_mul hgm)
    (hfm.star.integrable_mul hdg)).symm.trans hzero

omit [DecidableEq ι] in
theorem scalar_continuous :
    Continuous (scalar : FormJet (PeriodicL2 ι L) ι → PeriodicL2 ι L) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous

omit [DecidableEq ι] in
theorem gradient_continuous (i : ι) :
    Continuous (fun u : FormJet (PeriodicL2 ι L) ι => gradient u i) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) (some i)).continuous

theorem periodic_weak_derivative {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) (i : ι)
    (hfm : MemLp f 2 (periodicLaw ι L))
    (hdf : MemLp (periodicDerivative ι L f i) 2 (periodicLaw ι L))
    (G : Set (Periodic ι L)) (u : FormJet (PeriodicL2 ι L) ι)
    (hu : u ∈ periodicFormDomain ι L G) :
    inner ℂ (hdf.toLp _) (scalar u) + inner ℂ (hfm.toLp _) (gradient u i) = 0 := by
  have hc : IsClosed {v : FormJet (PeriodicL2 ι L) ι |
      inner ℂ (hdf.toLp _) (scalar v) + inner ℂ (hfm.toLp _) (gradient v i) = 0} :=
    isClosed_eq ((continuous_const.inner (scalar_continuous ι L)).add
      (continuous_const.inner (gradient_continuous ι L i))) continuous_const
  apply closure_minimal (t := {v | _}) ?_ hc hu
  rintro v ⟨g, hg, _, _, hgm, hdg, rfl⟩
  exact periodic_smooth_integration_by_parts ι L hf hg i hfm hgm hdf (hdg i)

end SFLean.Full.W.UFK28S

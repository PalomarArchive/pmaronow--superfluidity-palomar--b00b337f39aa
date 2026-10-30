module

public import SFLean.W.RESID315.NativeAction
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel
public import SFLean.W.UFK.Port.W_RESID315_Labelled

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID315


set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib CRM
open SFLean.Full.W CRM14 THW018

/-- The labelled weak heat action holds on the full ambient named law. -/
theorem P_W_RESID315_native_weak_action (hfk : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement) (hb : _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement)
    (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (U : _root_.Set _root_.SFLean.Full.Thermal.Energy.Point) (hU : _root_.SFLean.Full.Thermal.Energy.geometryValid (.container U)) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (u : _root_.SFLean.Full.Thermal.Energy.Jet (.container U) j)
    (hu : u ∈ _root_.SFLean.Full.Thermal.Energy.formDomain (.container U) r j _root_.Set.univ _root_.Bool.false) (E : ℝ)
    (hw : ∀ v ∈ _root_.SFLean.Full.Thermal.Energy.formDomain (.container U) r j _root_.Set.univ _root_.Bool.false,
      _root_.SFLean.Full.Thermal.Energy.formPair (fun _ => 0) v u = (E : ℂ) * _root_.Inner.inner ℂ v.1 u.1)
    (t : ℝ) (ht : 0 < t) :
    ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j,
      (∫ Y, (_root_.SFLean.Full.W.CRM14.nativeKernel U r j t X Y : ℂ) * u.1 Y
        ∂_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j) = (_root_.Real.exp (-t*E) : ℂ) * u.1 X := by
  let μ := _root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j
  let := _root_.SFLean.Full.W.THW079.configLaw_sigmaFinite (.container U) j
  let k : _root_.SFLean.Full.Thermal.Energy.Config j → _root_.SFLean.Full.Thermal.Energy.Config j → ℂ := fun X Y => (_root_.SFLean.Full.W.CRM14.nativeKernel U r j t X Y : ℂ)
  obtain ⟨_, hm, B, _, hB⟩ := hb U hU r j t hr ht
  have hk : _root_.Measurable (_root_.Function.uncurry k) := hm.complex_ofReal
  have hb' (X Y : _root_.SFLean.Full.Thermal.Energy.Config j) : ‖k X Y‖ ≤ B := by
    rw [_root_.Complex.norm_real, _root_.Real.norm_eq_abs, _root_.abs_of_nonneg (_root_.SFLean.Full.W.CRM14.nativeKernel_nonneg U r j t X Y)]
    exact hB X Y
  have hl (X Y : _root_.SFLean.Full.Thermal.Energy.Config j) (hX : X ∉ _root_.SFLean.Full.W.CRM14.box U j) : k X Y = 0 := by
    rw [show k X Y = (_root_.SFLean.Full.W.CRM14.nativeKernel U r j t Y X : ℂ) from
      _root_.congrArg _root_.Complex.ofReal (_root_.SFLean.Full.W.CRM14.nativeKernel_symm U hU.1.1 r j t X Y)]
    simp only [_root_.SFLean.Full.W.CRM14.nativeKernel_zero_right U r j t Y X hX, _root_.Complex.ofReal_zero]
  have hr' (X Y : _root_.SFLean.Full.Thermal.Energy.Config j) (hY : Y ∉ _root_.SFLean.Full.W.CRM14.box U j) : k X Y = 0 := by
    simp only [k, _root_.SFLean.Full.W.CRM14.nativeKernel_zero_right U r j t X Y hY, _root_.Complex.ofReal_zero]
  let ha := _root_.SFLean.Full.W.RESID315.supported_kernel_action_memLp μ (_root_.SFLean.Full.W.CRM14.box U j) (_root_.SFLean.Full.W.CRM14.box_measurable U hU.1.1 j)
    (_root_.SFLean.Full.W.CRM14.box_finite U hU j) k hk B hb' hl hr' u.1
  let a : _root_.SFLean.Full.Thermal.Energy.Scalar (.container U) j := ha.toLp _
  have hmem : a ∈ _root_.SFLean.Full.Operators.physicalSpace (_root_.SFLean.Full.Contrib.CRM.labelledJets U r j) := by
    apply _root_.SFLean.Full.W.RESID315.labelled_carrier_mem U r j
    apply _root_.SFLean.Full.W.THW018.container_labelled_density U hU r j
    filter_upwards [ha.coeFn_toLp] with X hX
    intro hout
    rw [hX]
    apply _root_.MeasureTheory.integral_eq_zero_of_ae
    exact _root_.Filter.Eventually.of_forall fun Y => by
      have hz := _root_.SFLean.Full.W.CRM14.nativeKernel_zero_outside U r j t Y X hout
      rw [_root_.SFLean.Full.W.CRM14.nativeKernel_symm U hU.1.1 r j t Y X] at hz
      simp only [k, hz, _root_.Complex.ofReal_zero, _root_.MulZeroClass.zero_mul, _root_.Pi.zero_apply]
  let G := _root_.SFLean.Full.Operators.physicalSpace (_root_.SFLean.Full.Contrib.CRM.labelledJets U r j)
  let a' : G := ⟨a, hmem⟩
  let u' : G := ⟨u.1, _root_.SFLean.Full.W.RESID315.labelled_scalar_mem U r j u hu⟩
  have he : a' = (_root_.Real.exp (-t*E) : ℂ) • u' := by
    apply _root_.ext_inner_left ℂ
    intro g
    obtain ⟨hi, hp⟩ := SFLean.Full.W.UFK.P_W_RESID315_labelled_weak_pairing hfk h U hU r hr j u hu E hw t ht g
    change _root_.Inner.inner ℂ (g : _root_.SFLean.Full.Thermal.Energy.Scalar (.container U) j) a =
      _root_.Inner.inner ℂ (g : _root_.SFLean.Full.Thermal.Energy.Scalar (.container U) j) ((_root_.Real.exp (-t*E) : ℂ) • u.1)
    rw [_root_.SFLean.Full.W.RESID315.supported_kernel_action_pairing μ (_root_.SFLean.Full.W.CRM14.box U j) (_root_.SFLean.Full.W.CRM14.box_measurable U hU.1.1 j)
      (_root_.SFLean.Full.W.CRM14.box_finite U hU j) k hk B hb' hl hr' u.1 g hi]
    exact hp.symm
  have he' : a = (_root_.Real.exp (-t*E) : ℂ) • u.1 := _root_.congrArg _root_.Subtype.val he
  have hae := ha.coeFn_toLp
  change a =ᵐ[μ] _ at hae
  rw [he'] at hae
  filter_upwards [hae, _root_.MeasureTheory.Lp.coeFn_smul (_root_.Real.exp (-t*E) : ℂ) u.1] with X hX hs
  exact hX.symm.trans hs

end SFLean.Full.W.UFK

module

public import SFLean.W.RESID315.Labelled
public import SFLean.W.RESID315.BoundedAction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID315
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib CRM
open SFLean.Full.W CRM14 THW018

theorem labelled_carrier_mem (U : Set Point) (r : ℝ) (j : ℕ)
    {f : Scalar (.container U) j} (hf : f ∈ scalarCarrier (.container U) r j false) :
    f ∈ Operators.physicalSpace (labelledJets U r j) := by
  apply closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) hf
  rintro _ ⟨u, hu, rfl⟩
  exact labelled_scalar_mem U r j u hu

/-- The labelled weak heat action holds on the full ambient named law. -/
theorem native_weak_action (hfk : LabelledFKStatement) (hb : NativeKernelBoundsStatement)
    (h : BHYP.FeynmanKacStatement)
    (U : Set Point) (hU : geometryValid (.container U)) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (u : Jet (.container U) j)
    (hu : u ∈ formDomain (.container U) r j univ false) (E : ℝ)
    (hw : ∀ v ∈ formDomain (.container U) r j univ false,
      formPair (fun _ => 0) v u = (E : ℂ) * inner ℂ v.1 u.1)
    (t : ℝ) (ht : 0 < t) :
    ∀ᵐ X ∂configLaw (.container U) j,
      (∫ Y, (nativeKernel U r j t X Y : ℂ) * u.1 Y
        ∂configLaw (.container U) j) = (Real.exp (-t*E) : ℂ) * u.1 X := by
  let μ := configLaw (.container U) j
  let := THW079.configLaw_sigmaFinite (.container U) j
  let k : Config j → Config j → ℂ := fun X Y => (nativeKernel U r j t X Y : ℂ)
  obtain ⟨_, hm, B, _, hB⟩ := hb U hU r j t hr ht
  have hk : Measurable (Function.uncurry k) := hm.complex_ofReal
  have hb' (X Y : Config j) : ‖k X Y‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nativeKernel_nonneg U r j t X Y)]
    exact hB X Y
  have hl (X Y : Config j) (hX : X ∉ box U j) : k X Y = 0 := by
    rw [show k X Y = (nativeKernel U r j t Y X : ℂ) from
      congrArg Complex.ofReal (nativeKernel_symm U hU.1.1 r j t X Y)]
    simp only [nativeKernel_zero_right U r j t Y X hX, Complex.ofReal_zero]
  have hr' (X Y : Config j) (hY : Y ∉ box U j) : k X Y = 0 := by
    simp only [k, nativeKernel_zero_right U r j t X Y hY, Complex.ofReal_zero]
  let ha := supported_kernel_action_memLp μ (box U j) (box_measurable U hU.1.1 j)
    (box_finite U hU j) k hk B hb' hl hr' u.1
  let a : Scalar (.container U) j := ha.toLp _
  have hmem : a ∈ Operators.physicalSpace (labelledJets U r j) := by
    apply labelled_carrier_mem U r j
    apply container_labelled_density U hU r j
    filter_upwards [ha.coeFn_toLp] with X hX
    intro hout
    rw [hX]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun Y => by
      have hz := nativeKernel_zero_outside U r j t Y X hout
      rw [nativeKernel_symm U hU.1.1 r j t Y X] at hz
      simp only [k, hz, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  let G := Operators.physicalSpace (labelledJets U r j)
  let a' : G := ⟨a, hmem⟩
  let u' : G := ⟨u.1, labelled_scalar_mem U r j u hu⟩
  have he : a' = (Real.exp (-t*E) : ℂ) • u' := by
    apply ext_inner_left ℂ
    intro g
    obtain ⟨hi, hp⟩ := labelled_weak_pairing hfk h U hU r hr j u hu E hw t ht g
    change inner ℂ (g : Scalar (.container U) j) a =
      inner ℂ (g : Scalar (.container U) j) ((Real.exp (-t*E) : ℂ) • u.1)
    rw [supported_kernel_action_pairing μ (box U j) (box_measurable U hU.1.1 j)
      (box_finite U hU j) k hk B hb' hl hr' u.1 g hi]
    exact hp.symm
  have he' : a = (Real.exp (-t*E) : ℂ) • u.1 := congrArg Subtype.val he
  have hae := ha.coeFn_toLp
  change a =ᵐ[μ] _ at hae
  rw [he'] at hae
  filter_upwards [hae, Lp.coeFn_smul (Real.exp (-t*E) : ℂ) u.1] with X hX hs
  exact hX.symm.trans hs

end SFLean.Full.W.RESID315

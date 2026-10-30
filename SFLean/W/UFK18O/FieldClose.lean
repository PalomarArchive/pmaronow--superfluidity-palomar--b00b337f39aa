module

public import SFLean.W.UFK18O.FieldDictionary
public import SFLean.W.UFK07S.Close
public import SFLean.W.UFK18S.Composition

@[expose] public section

/-! Weighted periodic mass and kernel convolution, the two UFK18S residual nodes,
and the exact composition leaf. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

attribute [local irreducible] periodicMass periodicKernel fieldLatticeSum

theorem periodicFieldMass_convolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (s t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V ⟨s.val+t.val, add_pos s.property t.property⟩ x y =
      ∫⁻ z, periodicMass ι L κ G V s x z * periodicMass ι L κ G V t z y ∂periodicLaw ι L := by
  rw [periodicMass_eq_fieldLatticeSum κ hκ G hG V hV M hbound]
  change fieldLatticeSum L κ G V (addDuration s t)
    (periodicRepresentative ι L x) (periodicRepresentative ι L y) = _
  rw [fieldLatticeSum_convolution κ hκ G hG V hV M hbound s t]
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V s x z) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V hV M hbound s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V t z y) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V hV M hbound t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  rw [← cellLaw_project ι L]
  have hmap := lintegral_map (μ := cellLaw ι L)
    (f := fun z => periodicMass ι L κ G V s x z * periodicMass ι L κ G V t z y)
    (hs.mul ht) (show Measurable (periodicProject ι L) by unfold periodicProject; fun_prop)
  rw [hmap]
  apply lintegral_congr_ae
  filter_upwards [cellLaw_ae_mem ι L] with z hz
  rw [periodicMass_eq_fieldLatticeSum κ hκ G hG V hV M hbound,
    periodicMass_eq_fieldLatticeSum κ hκ G hG V hV M hbound, representative_project ι L hz]

theorem periodicFieldKernel_convolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M) (s t : Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G V ⟨s.val+t.val, add_pos s.property t.property⟩ x y =
      ∫ z, periodicKernel ι L κ G V s x z * periodicKernel ι L κ G V t z y
        ∂periodicLaw ι L := by
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V s x z) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V hV M hbound s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V t z y) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V hV M hbound t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  have hn (u : Duration) (a b : Periodic ι L) : periodicMass ι L κ G V u a b ≠ ⊤ :=
    HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG V hV M hM hbound u a b
  rw [UFK18S.periodicKernel_eq ι L κ hκ G hG V hV M hM hbound,
    periodicFieldMass_convolution L κ hκ G hG V hV M hbound s t x y,
    ← integral_toReal (μ := periodicLaw ι L)
      (f := fun z => periodicMass ι L κ G V s x z * periodicMass ι L κ G V t z y)
      (hs.mul ht).aemeasurable
      (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (hn s x z) (hn t z y))),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_mul, Complex.ofReal_mul,
      UFK18S.periodicKernel_eq ι L κ hκ G hG V hV M hM hbound,
      UFK18S.periodicKernel_eq ι L κ hκ G hG V hV M hM hbound]

theorem PeriodicFieldKernelConvolutionStatement_holds :
    Contrib.UFK18S.PeriodicFieldKernelConvolutionStatement := by
  intro ι _ _ L κ hκ G hG V hV M hM hbound s t _
  refine ae_of_all _ fun p => ?_
  exact (periodicFieldKernel_convolution L κ hκ G hG V hV M hM hbound s t p.1 p.2).symm

theorem PeriodicSupportedCarrierStatement_holds :
    Contrib.UFK18S.PeriodicSupportedCarrierStatement := by
  intro ι _ _ L G hG f hf
  rw [carrier_eq_supported hG]
  exact hf

theorem PeriodicFieldCompositionStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicFieldCompositionStatement :=
  UFK18S.PeriodicFieldCompositionStatement_of_residuals
    PeriodicSupportedCarrierStatement_holds PeriodicFieldKernelConvolutionStatement_holds

end SFLean.Full.W.UFK18O

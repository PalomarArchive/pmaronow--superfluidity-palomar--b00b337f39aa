module

public import SFLean.W.UFK07S.Composition
public import SFLean.W.UFK07S.Dictionary

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP

attribute [local irreducible] periodicMass latticeSum

theorem PeriodicZeroMassConvolutionStatement_holds :
    Contrib.UFK07S.PeriodicZeroMassConvolutionStatement := by
  intro ι _ _ L κ hκ G hG s t x y
  rw [periodicMass_eq_latticeSum κ hκ G hG]
  change latticeSum L κ G (Defs.Paths.addDuration s t)
    (periodicRepresentative ι L x) (periodicRepresentative ι L y) = _
  rw [latticeSum_convolution κ hκ G hG s t]
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) s x z) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) t z y) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  rw [← cellLaw_project ι L]
  have hmap := lintegral_map (μ := cellLaw ι L)
    (f := fun z => periodicMass ι L κ G (fun _ => 0) s x z *
      periodicMass ι L κ G (fun _ => 0) t z y)
    (hs.mul ht) (show Measurable (periodicProject ι L) by unfold periodicProject; fun_prop)
  rw [hmap]
  apply lintegral_congr_ae
  filter_upwards [cellLaw_ae_mem ι L] with z hz
  rw [periodicMass_eq_latticeSum κ hκ G hG,
    periodicMass_eq_latticeSum κ hκ G hG, representative_project ι L hz]

theorem PeriodicZeroCompositionStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicZeroCompositionStatement :=
  PeriodicZeroCompositionStatement_of_mass_convolution PeriodicZeroMassConvolutionStatement_holds

end SFLean.Full.W.UFK07S

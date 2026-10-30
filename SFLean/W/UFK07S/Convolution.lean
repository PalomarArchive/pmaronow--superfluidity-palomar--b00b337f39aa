module

public import SFLean.Full.Contrib.UFK07S.Residuals
public import SFLean.W.HFKA06.KernelBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP

attribute [local irreducible] periodicMass periodicKernel

theorem kernel_convolution_of_mass
    (hconv : Contrib.UFK07S.PeriodicZeroMassConvolutionStatement)
    (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (s t : Defs.Paths.Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G (fun _ => 0) ⟨s.val+t.val, add_pos s.property t.property⟩ x y =
      ∫ z, periodicKernel ι L κ G (fun _ => 0) s x z *
        periodicKernel ι L κ G (fun _ => 0) t z y ∂periodicLaw ι L := by
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) s x z) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) t z y) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  have hm := hs.mul ht
  have hn (u : Defs.Paths.Duration) (a b : Periodic ι L) :
      periodicMass ι L κ G (fun _ => 0) u a b ≠ ⊤ :=
    HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG (fun _ => 0)
      measurable_const 0 le_rfl (by intro _; simp) u a b
  rw [HFKA06.periodicKernel_zero_eq ι L κ hκ G hG,
    hconv ι L κ hκ G hG s t x y,
    ← integral_toReal (μ := periodicLaw ι L)
      (f := fun z => periodicMass ι L κ G (fun _ => 0) s x z *
        periodicMass ι L κ G (fun _ => 0) t z y) hm.aemeasurable
      (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (hn s x z) (hn t z y))),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_mul, Complex.ofReal_mul,
      HFKA06.periodicKernel_zero_eq ι L κ hκ G hG,
      HFKA06.periodicKernel_zero_eq ι L κ hκ G hG]

end SFLean.Full.W.UFK07S

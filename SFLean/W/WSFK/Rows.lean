module

public import SFLean.Full.Contrib.CC01.HalfTrace.IntegralAction
public import SFLean.Full.Thermal.Sandwich.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.WSFK
open SFLean.Full.Thermal.Sandwich

theorem represents_of_bounded_pairings {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (k : X → X → ℝ) (hk : Measurable (fun xy : X × X => (k xy.1 xy.2 : ℂ)))
    (C : ℝ) (hC : ∀ x y, ‖(k x y : ℂ)‖ ≤ C)
    (hp : ∀ f g : Lp ℂ 2 μ,
      Integrable (fun z : X × X => star (g z.1) * (k z.1 z.2 : ℂ) * f z.2) (μ.prod μ) ∧
      inner ℂ g (T f) = ∫ z, star (g z.1) * (k z.1 z.2 : ℂ) * f z.2 ∂(μ.prod μ)) :
    RealKernelRepresents μ T k := by
  refine ⟨MemLp.of_bound hk.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => hC z.1 z.2), ?_⟩
  intro f
  let v := (Contrib.CC01.HalfTrace.bounded_kernel_action_memLp
    (fun z : X × X => (k z.1 z.2 : ℂ)) hk C (fun z => hC z.1 z.2) f).toLp _
  have he : T f = v := by
    apply ext_inner_left ℂ
    intro g
    exact (hp f g).2.trans
      (Contrib.CC01.HalfTrace.bounded_kernel_action_pairing _ hk C
        (fun z => hC z.1 z.2) f g (hp f g).1).symm
  have hv := (Contrib.CC01.HalfTrace.bounded_kernel_action_memLp
    (fun z : X × X => (k z.1 z.2 : ℂ)) hk C (fun z => hC z.1 z.2) f).coeFn_toLp
  rw [he]
  filter_upwards [hv] with x hx
  exact ⟨Contrib.CC01.HalfTrace.bounded_kernel_section_integrable _ hk C
    (fun z => hC z.1 z.2) f x, hx⟩

end SFLean.Full.W.WSFK

module

public import SFLean.W.RESID315.BoundedAction
public import SFLean.W.RESID401S.Inclusion

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID401S

theorem kernel_action_identification {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (s : Set X) (hs : MeasurableSet s) (hf : μ s ≠ ⊤)
    (k : X → X → ℂ) (hk : Measurable (Function.uncurry k))
    (B : ℝ) (hB : ∀ x y, ‖k x y‖ ≤ B)
    (hl : ∀ x y, x ∉ s → k x y = 0) (hr : ∀ x y, y ∉ s → k x y = 0)
    (E : Submodule ℂ (Lp ℂ 2 μ)) (T : E →L[ℂ] E) (f : E)
    (hT : ∀ g : E, Integrable (fun z : X × X => star (g.val z.1) * k z.1 z.2 * f.val z.2)
        (μ.prod μ) ∧ inner ℂ g (T f) =
        ∫ z : X × X, star (g.val z.1) * k z.1 z.2 * f.val z.2 ∂(μ.prod μ))
    (hm : (RESID315.supported_kernel_action_memLp μ s hs hf k hk B hB hl hr f.val).toLp _ ∈ E) :
    (T f).val = (RESID315.supported_kernel_action_memLp μ s hs hf k hk B hB hl hr f.val).toLp _ := by
  have he : T f = ⟨_, hm⟩ := by
    apply ext_inner_left ℂ
    intro g
    exact (hT g).2.trans
      (RESID315.supported_kernel_action_pairing μ s hs hf k hk B hB hl hr f.val g.val (hT g).1).symm
  exact congrArg Subtype.val he

theorem kernel_inclusion {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (s : Set X) (hs : MeasurableSet s) (hf : μ s ≠ ⊤)
    (k : X → X → ℂ) (hk : Measurable (Function.uncurry k))
    (B : ℝ) (hB : ∀ x y, ‖k x y‖ ≤ B)
    (hl : ∀ x y, x ∉ s → k x y = 0) (hr : ∀ x y, y ∉ s → k x y = 0)
    (D E : Submodule ℂ (Lp ℂ 2 μ)) (hDE : D ≤ E) (T : E →L[ℂ] E) (f : D)
    (hT : ∀ g : E, Integrable (fun z : X × X => star (g.val z.1) * k z.1 z.2 * f.val z.2)
        (μ.prod μ) ∧ inner ℂ g (T (inclusionIsometry D E hDE f)) =
        ∫ z : X × X, star (g.val z.1) * k z.1 z.2 * f.val z.2 ∂(μ.prod μ))
    (hm : (RESID315.supported_kernel_action_memLp μ s hs hf k hk B hB hl hr f.val).toLp _ ∈ D) :
    T (inclusionIsometry D E hDE f) ∈ range (inclusionIsometry D E hDE) := by
  apply (inclusionIsometry_mem_range D E hDE _).mpr
  rw [kernel_action_identification μ s hs hf k hk B hB hl hr E T
    (inclusionIsometry D E hDE f) hT (hDE hm)]
  exact hm

end SFLean.Full.W.RESID401S

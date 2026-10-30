module

public import SFLean.Full.Contrib.CC01.HalfTrace.IntegralAction
public import SFLean.W.SDX036.Spectral
public import SFLean.Full.Thermal.Sandwich.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CC01.HalfTrace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → X → ℝ) (hk : Measurable (fun z : X × X => (k z.1 z.2 : ℂ)))
    (C : ℝ) (hb : ∀ z : X × X, ‖(k z.1 z.2 : ℂ)‖ ≤ C)

def kernelAction (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (bounded_kernel_action_memLp (fun z => (k z.1 z.2 : ℂ)) hk C hb f).toLp _

theorem kernelAction_coe (f : Lp ℂ 2 μ) :
    kernelAction μ k hk C hb f =ᵐ[μ] fun x => ∫ y, (k x y : ℂ) * f y ∂μ :=
  MemLp.coeFn_toLp _

include hk C hb in
theorem kernel_pairing_integrable (f g : Lp ℂ 2 μ) :
    Integrable (fun z : X × X => star (g z.1) * (k z.1 z.2 : ℂ) * f z.2)
      (μ.prod μ) := by
  have hg : Integrable (g : X → ℂ) μ := (Lp.memLp g).integrable (by norm_num)
  have hgs : Integrable (fun x => star (g x)) μ :=
    hg.norm.mono' hg.aestronglyMeasurable.star
      (Filter.Eventually.of_forall fun x => (norm_star _).le)
  have hi := hgs.mul_prod ((Lp.memLp f).integrable (by norm_num))
  convert hi.mul_bdd hk.aestronglyMeasurable (Filter.Eventually.of_forall hb) using 1
  funext z
  ring

theorem kernelAction_symmetric (hs : ∀ x y, k x y = k y x) (f g : Lp ℂ 2 μ) :
    inner ℂ g (kernelAction μ k hk C hb f) =
      inner ℂ (kernelAction μ k hk C hb g) f := by
  rw [← inner_conj_symm (kernelAction μ k hk C hb g) f]
  change inner ℂ g ((bounded_kernel_action_memLp _ hk C hb f).toLp _) = _
  rw [bounded_kernel_action_pairing _ hk C hb f g
    (kernel_pairing_integrable μ k hk C hb f g)]
  change _ = starRingEnd ℂ (inner ℂ f
    ((bounded_kernel_action_memLp _ hk C hb g).toLp _))
  rw [bounded_kernel_action_pairing _ hk C hb g f
    (kernel_pairing_integrable μ k hk C hb g f), ← integral_conj]
  rw [← integral_prod_swap (fun z : X × X =>
    star (g z.1) * (k z.1 z.2 : ℂ) * f z.2)]
  apply integral_congr_ae
  have hr (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  exact Filter.Eventually.of_forall fun z => by
    simp only [Prod.swap, star_mul, star_star, starRingEnd_apply,
      hr, hs z.2 z.1]
    ring

theorem kernelRepresents_of_basis (S : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace S]
    {I : Type*} (K : Hamiltonian S I) (hK : HeatRegular K) (t : ℝ) (ht : 0 < t)
    (hs : ∀ x y, k x y = k y x)
    (hm : ∀ f, kernelAction μ k hk C hb f ∈ S)
    (he : ∀ j, kernelAction μ k hk C hb (K.basis j : Lp ℂ 2 μ) =
      (Real.exp (-t * K.energy j) : ℂ) • (K.basis j : Lp ℂ 2 μ)) :
    RealKernelRepresents μ
      (S.subtypeL.comp ((heat K t).comp S.subtypeL.adjoint)) k := by
  refine ⟨MemLp.of_bound hk.aestronglyMeasurable C
    (Filter.Eventually.of_forall hb), fun f => ?_⟩
  have hf : (⟨kernelAction μ k hk C hb f, hm f⟩ : S) =
      heat K t (S.subtypeL.adjoint f) := by
    apply K.basis.repr.injective
    apply lp.ext
    funext j
    simp only [HilbertBasis.repr_apply_apply, SDX036.heat_inner K hK t ht,
      ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (K.basis j : Lp ℂ 2 μ) (kernelAction μ k hk C hb f) = _
    rw [kernelAction_symmetric μ k hk C hb hs f, he j, inner_smul_left,
      Complex.conj_ofReal]
    rfl
  have hf' := congrArg Subtype.val hf
  filter_upwards [kernelAction_coe μ k hk C hb f] with x hx
  refine ⟨bounded_kernel_section_integrable _ hk C hb f x, ?_⟩
  change ((heat K t (S.subtypeL.adjoint f) : S) : Lp ℂ 2 μ) x = _
  rw [← hf']
  exact hx

end SFLean.Full.W.CMM06

module

public import SFLean.W.DEDUP202.Spectrum
public import SFLean.Full.Thermal.Sandwich.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP202
open SFLean.Full.Operators

def quotientAction (N : ℕ) (L : Length) (r t C : ℝ)
    (hb : ∀ z : Configuration N L × Configuration N L,
      ‖SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2‖ ≤ C)
    (f : TorusL2 N L) : TorusL2 N L := by
  letI := OPW009.torusLaw_finite N L
  exact (SFLean.Full.Contrib.CC01.HalfTrace.bounded_kernel_action_memLp
    (fun z => SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2)
    (F2OP007.torusKernel_measurable N L r t) C hb f).toLp _

theorem quotientAction_coe (N : ℕ) (L : Length) (r t C : ℝ)
    (hb : ∀ z : Configuration N L × Configuration N L,
      ‖SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2‖ ≤ C)
    (f : TorusL2 N L) :
    quotientAction N L r t C hb f =ᵐ[torusLaw N L]
      fun X => ∫ Y, SFLean.Full.Fix2.OP.torusKernel N L r t X Y * f Y ∂torusLaw N L := by
  letI := OPW009.torusLaw_finite N L
  exact MemLp.coeFn_toLp _

theorem quotientAction_pairing (N : ℕ) (L : Length) (r t C : ℝ) (ht : 0 < t)
    (hb : ∀ z : Configuration N L × Configuration N L,
      ‖SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2‖ ≤ C)
    (f g : TorusL2 N L) :
    inner ℂ g (quotientAction N L r t C hb f) =
      ∫ z, star (g z.1) * SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2 * f z.2
        ∂(torusLaw N L).prod (torusLaw N L) := by
  letI := OPW009.torusLaw_finite N L
  exact SFLean.Full.Contrib.CC01.HalfTrace.bounded_kernel_action_pairing _
    (F2OP007.torusKernel_measurable N L r t) C hb f g
      (F2OP007.torusKernel_pairing_integrable N L r t ht f g)

theorem quotientAction_symmetric (N : ℕ) (L : Length) (r t C : ℝ) (ht : 0 < t)
    (hb : ∀ z : Configuration N L × Configuration N L,
      ‖SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2‖ ≤ C)
    (f g : TorusL2 N L) :
    inner ℂ g (quotientAction N L r t C hb f) =
      inner ℂ (quotientAction N L r t C hb g) f := by
  letI := OPW009.torusLaw_finite N L
  rw [← inner_conj_symm (quotientAction N L r t C hb g) f,
    quotientAction_pairing N L r t C ht hb f g,
    quotientAction_pairing N L r t C ht hb g f, ← integral_conj]
  rw [← integral_prod_swap (fun z : Configuration N L × Configuration N L =>
    star (g z.1) * SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2 * f z.2)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only [Prod.swap]
  simp only [star_mul, star_star, CC01.HalfTrace.kernel_star, starRingEnd_apply,
    CC01.HalfTrace.kernel_symmetry N L r t z.2 z.1]
  ring

theorem quotientAction_basis (N : ℕ) (hN : 0 < N) (L : Length) (r t C : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) (ht : 0 < t)
    (hb : ∀ z : Configuration N L × Configuration N L,
      ‖SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2‖ ≤ C) (j : ℕ) :
    quotientAction N L r t C hb (torusBasis N hN L r hr hne j : TorusL2 N L) =
      (Real.exp (-t * (torusHamiltonian N hN L r hr hne).energy j) : ℂ) •
        (torusBasis N hN L r hr hne j : TorusL2 N L) := by
  rw [torusBasis_coe]
  apply Lp.ext
  filter_upwards [quotientAction_coe N L r t C hb _,
    CC01.HalfTrace.spectral_kernel_action N hN L r t hr hne ht j,
    Lp.coeFn_smul (Real.exp (-t * (torusHamiltonian N hN L r hr hne).energy j) : ℂ)
      (scalar (spectralJets (torusFormDomain N L r) kinetic kineticPair j))]
    with X h₀ h₁ h₂
  exact h₀.trans (h₁.trans h₂.symm)

theorem quotientAction_eq (N : ℕ) (hN : 0 < N) (L : Length) (r t C : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) (ht : 0 < t)
    (hb : ∀ z : Configuration N L × Configuration N L,
      ‖SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2‖ ≤ C)
    (f : TorusL2 N L) :
    quotientAction N L r t C hb f =
      heatOperator (torusFormDomain N L r) kinetic kineticPair t f := by
  letI := OPW009.torusLaw_finite N L
  let A := quotientAction N L r t C hb f
  have hA : A ∈ torusSpace N L r :=
    CC01.HalfTrace.action_mem_space N L r t C hb f
  let i := (torusSpace N L r).subtypeL
  let K := torusHamiltonian N hN L r hr hne
  have he : (⟨A, hA⟩ : torusSpace N L r) =
      SFLean.Full.Thermal.Sandwich.heat K t (i.adjoint f) := by
    apply K.basis.repr.injective
    apply lp.ext
    funext j
    simp only [HilbertBasis.repr_apply_apply, SDX036.heat_inner K
      (torusHamiltonian_regular N hN L r hr hne) t ht,
      ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (torusBasis N hN L r hr hne j : TorusL2 N L) A = _
    rw [quotientAction_symmetric N L r t C ht hb f,
      quotientAction_basis N hN L r t C hr hne ht hb j, inner_smul_left,
      Complex.conj_ofReal]
    rfl
  have he' := congrArg (fun g : torusSpace N L r => (g : TorusL2 N L)) he
  rw [← torus_heat_extended N hN L r hr hne t ht]
  exact he'

theorem torus_kernel_represents (N : ℕ) (hN : 0 < N) (L : Length) (r : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) (t : ℝ) (ht : 0 < t) :
    SFLean.Full.Thermal.Sandwich.RealKernelRepresents (torusLaw N L)
      (heatOperator (torusFormDomain N L r) kinetic kineticPair t)
      (fun X Y => (SFLean.Full.Defs.Paths.symmetrizedKernel N L r ⟨t, ht⟩ X Y).toReal) := by
  letI := OPW009.torusLaw_finite N L
  obtain ⟨C, _, hb⟩ := F2OP007.torusKernel_uniform_bound N L t ht
  refine ⟨?_, fun f => ?_⟩
  · simpa only [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht] using
      CC01.HalfTrace.kernel_memLp_prod N L r t ht
  · have hi := SFLean.Full.Contrib.CC01.HalfTrace.bounded_kernel_section_integrable
      (fun z => SFLean.Full.Fix2.OP.torusKernel N L r t z.1 z.2)
      (F2OP007.torusKernel_measurable N L r t) C (fun z => hb r z.1 z.2) f
    filter_upwards [quotientAction_coe N L r t C (fun z => hb r z.1 z.2) f] with X hX
    rw [quotientAction_eq N hN L r t C hr hne ht (fun z => hb r z.1 z.2) f] at hX
    constructor
    · simpa only [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht] using hi X
    · simpa only [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht] using hX

end SFLean.Full.W.DEDUP202

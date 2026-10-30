module

public import SFLean.W.CC01.CDT.Rows
public import SFLean.W.CC01.CDT.Spectrum
public import SFLean.Full.Contrib.CC01.CDT.Residual

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CDT

open SFLean.Full.Contrib.CC01.CDT

theorem action_eigenvector (hfk : ContainerEigenfunctionKernelStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    let v := scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j)
    let f : containerSpace N U a := ⟨v, spectral_vector_mem N hN U a hU hb ha hne j⟩
    (action_memLp N U a hU hb t ht f).toLp _ =
      (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) • v := by
  dsimp only
  apply Lp.ext
  filter_upwards [(action_memLp N U a hU hb t ht
    ⟨_, spectral_vector_mem N hN U a hU hb ha hne j⟩).coeFn_toLp,
    hfk N hN U a hU hb ha hne t ht j,
    Lp.coeFn_smul (Real.exp
      (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ)
      (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j))]
    with X hX hfkX hs
  exact hX.trans (hfkX.trans hs.symm)

theorem action_eq_heat (hfk : ContainerEigenfunctionKernelStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    (action_memLp N U a hU hb t ht f).toLp _ =
      heatOperator (containerFormDomain N U a) kinetic kineticPair t (f : ContainerL2 N) := by
  let A := (action_memLp N U a hU hb t ht f).toLp _
  let B := heatOperator (containerFormDomain N U a) kinetic kineticPair t (f : ContainerL2 N)
  have hs := spectralJets_spec _ _ _ (minmax_exists N hN U a hU hb ha hne)
  apply Fix2.OP.eqOfClosedSpanCoefficients (containerSpace N U a) _ hs.2.2.2.1
    A B (action_mem_space N U a hU hb t ht f)
    (heat_mem_space N hN U a hU hb ha hne t ht f)
  intro j
  let v := scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j)
  let g : containerSpace N U a := ⟨v, spectral_vector_mem N hN U a hU hb ha hne j⟩
  calc
    _ = inner ℂ ((action_memLp N U a hU hb t ht g).toLp _) (f : ContainerL2 N) :=
      action_symmetric N U a hU hb t ht f g
    _ = _ := by
      rw [action_eigenvector hfk N hN U a hU hb ha hne t ht j,
        inner_smul_left, heat_coefficient N hN U a hU hb ha hne t ht]
      rw [Complex.conj_ofReal]

theorem heatKernel_of_eigenfunctions (hfk : ContainerEigenfunctionKernelStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 := by
  intro N hN U a hU hb ha hne t ht f g
  refine ⟨F2OP008.containerKernel_pairing_integrable N U a hU hb t ht f g, ?_⟩
  rw [← action_eq_heat hfk N hN U a hU hb ha hne t ht f]
  exact action_pairing N U a hU hb t ht f g

theorem eigenfunctions_of_heatKernel (hfk : Fix2.OP.ContainerHeatKernelStatementV2) :
    ContainerEigenfunctionKernelStatement := by
  intro N hN U a hU hb ha hne t ht j
  let v := scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j)
  let f : containerSpace N U a := ⟨v, spectral_vector_mem N hN U a hU hb ha hne j⟩
  let c : ℂ := Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal)
  let A := (action_memLp N U a hU hb t ht f).toLp _
  have heq : A = c • v := by
    have hs : (⟨A, action_mem_space N U a hU hb t ht f⟩ : containerSpace N U a) = c • f := by
      apply ext_inner_left ℂ
      intro g
      change inner ℂ (g : ContainerL2 N) A = inner ℂ (g : ContainerL2 N) (c • v)
      rw [action_pairing N U a hU hb t ht f g,
        ← (hfk N hN U a hU hb ha hne t ht f g).2,
        heat_spectral_action N hN U a hU hb ha hne t ht j]
    exact congrArg Subtype.val hs
  filter_upwards [(action_memLp N U a hU hb t ht f).coeFn_toLp,
    Lp.coeFn_smul c v] with X hX hc
  change A X = _ at hX
  rw [heq] at hX
  exact hX.symm.trans hc

theorem heatKernel_iff_eigenfunctions :
    Fix2.OP.ContainerHeatKernelStatementV2 ↔ ContainerEigenfunctionKernelStatement :=
  ⟨eigenfunctions_of_heatKernel, heatKernel_of_eigenfunctions⟩

end SFLean.Full.W.CC01.CDT

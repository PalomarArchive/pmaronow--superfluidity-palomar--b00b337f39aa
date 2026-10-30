module

public import SFLean.W.CC01.CDT.KernelIdentification
public import SFLean.W.RELNC.S01

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX01
open SFLean.Full.Operators

theorem kinetic_heat_on_weakEigenvector
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t)
    (e : ℝ) (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a)
    (he : ∀ v ∈ containerFormDomain N U a,
      kineticPair v u = (e : ℂ) * inner ℂ (scalar v) (scalar u)) :
    heatOperator (containerFormDomain N U a) kinetic kineticPair t (scalar u) =
      (Real.exp (-t * e) : ℂ) • scalar u := by
  have hs := spectralJets_spec _ _ _ (CC01.CDT.minmax_exists N hN U a hU hb ha hne)
  have hmem : scalar u ∈ containerSpace N U a :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  apply SFLean.Full.Fix2.OP.eqOfClosedSpanCoefficients (containerSpace N U a) _
    hs.2.2.2.1 _ _ (CC01.CDT.heat_mem_space N hN U a hU hb ha hne t ht _)
    ((containerSpace N U a).smul_mem _ hmem)
  intro j
  rw [CC01.CDT.heat_coefficient N hN U a hU hb ha hne t ht, inner_smul_right]
  by_cases hj : (minmax scalar (containerFormDomain N U a) kinetic j).toReal = e
  · rw [hj]
  · have hsym := (kineticPairLaws (containerFormDomain N U a)).2.1
      (spectralJets (containerFormDomain N U a) kinetic kineticPair j) (hs.2.1 j) u hu
    rw [he _ (hs.2.1 j), hs.2.2.2.2.2 j u hu, Complex.star_def, map_mul,
      Complex.conj_ofReal, inner_conj_symm] at hsym
    have hn : (e : ℂ) -
        ((minmax scalar (containerFormDomain N U a) kinetic j).toReal : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (show e ≠
        (minmax scalar (containerFormDomain N U a) kinetic j).toReal from
          fun hh => hj hh.symm))
    have hz : ((e : ℂ) -
        ((minmax scalar (containerFormDomain N U a) kinetic j).toReal : ℂ)) *
        inner ℂ (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j))
          (scalar u) = 0 := by
      rw [sub_mul, hsym, sub_self]
    rw [(mul_eq_zero.mp hz).resolve_left hn, mul_zero, mul_zero]

theorem kernel_on_weakEigenvector
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t)
    (e : ℝ) (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a)
    (he : ∀ v ∈ containerFormDomain N U a,
      kineticPair v u = (e : ℂ) * inner ℂ (scalar v) (scalar u)) :
    ∀ᵐ X ∂ambientLaw N,
      (∫ Y, SFLean.Full.Fix2.OP.containerKernel N U a t X Y * scalar u Y
        ∂ambientLaw N) = (Real.exp (-t * e) : ℂ) * scalar u X := by
  let f : containerSpace N U a := ⟨scalar u,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)⟩
  have haction := CC01.CDT.action_eq_heat
    (CC01.CDT.eigenfunctions_of_heatKernel RELNC.ContainerHeatKernelStatementV2_holds)
    N hN U a hU hb ha hne t ht f
  rw [kinetic_heat_on_weakEigenvector N hN U a hU hb ha hne t ht e u hu he] at haction
  filter_upwards [(CC01.CDT.action_memLp N U a hU hb t ht f).coeFn_toLp,
    Lp.coeFn_smul (Real.exp (-t * e) : ℂ) (scalar u)] with X hX hc
  rw [haction] at hX
  exact hX.symm.trans hc

end SFLean.Full.W.CFIX01

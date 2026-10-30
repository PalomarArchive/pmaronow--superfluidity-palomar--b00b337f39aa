module

public import SFLean.Full.Operators.Fix.Reuse.OPW011.Cutoffs
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW011
open SFLean.Full.Operators

theorem interpolating_linearIndependent {N n : ℕ} {L : Length} {a : ℝ}
    (x : Fin n → Configuration N L) (f : Fin n → smoothFunctions N L a)
    (hf : ∀ i j, (f i).val (x j) =
      if i = j then (Fintype.card (Equiv.Perm (Fin N)) : ℂ) else 0) :
    LinearIndependent ℂ f := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hm : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have he : c i * (Fintype.card (Equiv.Perm (Fin N)) : ℂ) = 0 := by
    calc
      _ = ∑ j, c j * (f j).val (x i) := by simp [hf]
      _ = (∑ j, c j • f j).val (x i) := by simp
      _ = 0 := by rw [hc]; rfl
  exact (mul_eq_zero.mp he).resolve_right hm

theorem finite_jet_subspace {N n : ℕ} {L : Length} {a : ℝ}
    (f : Fin n → smoothFunctions N L a) (hf : LinearIndependent ℂ f) :
    ∃ E : Submodule ℂ (TorusJet N L), FiniteDimensional ℂ E ∧
      Module.finrank ℂ E = n ∧ (E : Set _) ⊆ torusFormDomain N L a ∧
      Set.InjOn (scalar (H := TorusL2 N L) (ι := Direction N)) (E : Set (TorusJet N L)) := by
  let J := jetLinearMap N L a
  have hJ : Function.Injective J := by
    intro u v he
    exact scalar_testJet_injective N L a (congrArg scalar he)
  have hli : LinearIndependent ℂ (fun i => testJet (f i)) :=
    hf.map' J (LinearMap.ker_eq_bot.mpr hJ)
  let E : Submodule ℂ (TorusJet N L) := Submodule.span ℂ (range (fun i => testJet (f i)))
  have hE : E ≤ J.range := Submodule.span_le.mpr (by
    rintro u ⟨i, rfl⟩
    exact ⟨f i, rfl⟩)
  refine ⟨E, FiniteDimensional.span_of_finite ℂ (finite_range _), ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  · intro u hu
    obtain ⟨g, rfl⟩ := hE hu
    exact subset_closure (testJet_mem g)
  · intro u hu v hv he
    obtain ⟨g, rfl⟩ := hE hu
    obtain ⟨h, rfl⟩ := hE hv
    exact congrArg testJet (scalar_testJet_injective N L a he)

theorem TorusInfiniteDimensionStatement_holds :
    SFLean.Full.Operators.TorusInfiniteDimensionStatement := by
  intro N hN L a _ha hne k
  obtain ⟨x, hx, hsep⟩ := exists_separate_configurations N hN L a hne (k + 1)
  obtain ⟨f, hf⟩ := exists_interpolating_tests x hx hsep
  exact finite_jet_subspace f (interpolating_linearIndependent x f hf)

end SFLean.Full.Operators.Fix.Reuse.OPW011

module

public import SFLean.W.MGX109.Geometry
public import SFLean.Full.Magnetic.SpectralNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX109
open SFLean.Full.Operators
open SFLean.Full.Magnetic
open SFLean.Full.Operators.Fix.Reuse.OPW011 (smoothFunctions jetLinearMap)

/-- Symmetric smooth torus functions whose support lies in the specified domain. -/
def supportedTests (p : Problem) : Submodule ℂ (smoothFunctions p.N p.M (-1)) where
  carrier := {f | tsupport f.val ⊆ p.domain}
  zero_mem' := by simp
  add_mem' := fun hf hg => (tsupport_add _ _).trans (union_subset hf hg)
  smul_mem' := fun c f hf =>
    (tsupport_smul_subset_right (fun _ => c) f.val).trans hf

def supportedJetMap (p : Problem) : supportedTests p →ₗ[ℂ] Jet p :=
  (jetLinearMap p.N p.M (-1)).comp (supportedTests p).subtype

theorem supportedJetMap_mem (p : Problem) (f : supportedTests p) :
    supportedJetMap p f ∈ symSmoothJets p := by
  let g := f.val
  have hg := Operators.Fix.Reuse.OPW011.test_memLp g
  have hd := Operators.Fix.Reuse.OPW011.derivative_memLp g
  refine ⟨g.val, ⟨g.property.1, HasCompactSupport.of_compactSpace _, f.property⟩,
    g.property.2.2, hg, hd, ?_⟩
  change Operators.Fix.Reuse.OPW011.testJet g = Magnetic.testJet p g.val
  simp only [Operators.Fix.Reuse.OPW011.testJet, Magnetic.testJet, toL2, dite_eq_left hg,
    dite_eq_left (hd _)]

theorem scalar_supportedJetMap_injective (p : Problem) :
    Function.Injective (fun f : supportedTests p => scalar (supportedJetMap p f)) := by
  intro f g he
  apply Subtype.ext
  exact Operators.Fix.Reuse.OPW011.scalar_testJet_injective p.N p.M (-1) he

theorem finite_supported_jet_subspace {p : Problem} {n : ℕ}
    (f : Fin n → smoothFunctions p.N p.M (-1))
    (hs : ∀ i, tsupport (f i).val ⊆ p.domain) (hf : LinearIndependent ℂ f) :
    ∃ E : Submodule ℂ (Jet p), FiniteDimensional ℂ E ∧
      Module.finrank ℂ E = n ∧ (E : Set _) ⊆ symFormDomain p ∧
      Set.InjOn (scalar (H := Hilbert p) (ι := Direction p.N)) (E : Set (Jet p)) := by
  let J := jetLinearMap p.N p.M (-1)
  have hJ : Function.Injective J := by
    intro u v he
    exact Operators.Fix.Reuse.OPW011.scalar_testJet_injective p.N p.M (-1)
      (congrArg scalar he)
  have hli : LinearIndependent ℂ (fun i => J (f i)) :=
    hf.map' J (LinearMap.ker_eq_bot.mpr hJ)
  let E : Submodule ℂ (Jet p) := Submodule.span ℂ (range (fun i => J (f i)))
  have hE : E ≤ J.range := Submodule.span_le.mpr (by
    rintro u ⟨i, rfl⟩
    exact ⟨f i, rfl⟩)
  have hS : E ≤ (supportedTests p).map J := Submodule.span_le.mpr (by
    rintro u ⟨i, rfl⟩
    exact ⟨f i, hs i, rfl⟩)
  refine ⟨E, FiniteDimensional.span_of_finite ℂ (finite_range _), ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := hS hu
    exact subset_closure (supportedJetMap_mem p ⟨g, hg⟩)
  · intro u hu v hv he
    obtain ⟨g, rfl⟩ := hE hu
    obtain ⟨h, rfl⟩ := hE hv
    exact congrArg J (Operators.Fix.Reuse.OPW011.scalar_testJet_injective p.N p.M (-1) he)

theorem N19InfiniteDimensionStatement_holds :
    SFLean.Full.Magnetic.N19InfiniteDimensionStatement := by
  intro p hp hne hpi k
  obtain ⟨x, hx, hsep⟩ := exists_separate_points p hp.1 hp.2.1 hne (k + 1)
  obtain ⟨f, hs, hf⟩ := exists_interpolating_supported_tests p hp.2.1 hpi x hx hsep
  exact finite_supported_jet_subspace f hs
    (Operators.Fix.Reuse.OPW011.interpolating_linearIndependent x f hf)

end SFLean.Full.W.MGX109

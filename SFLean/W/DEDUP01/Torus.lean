module

public import SFLean.W.ARM03.Torus

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP01
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem torus_infinite (L : OAI.HardSphere.Length)
    (hg : geometryValid (.torus L)) (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : nonzeroSector (.torus L) r j) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
  have hne := SFLean.Full.W.ARM03.sector_allowed_nonempty L hg r j hn
  have hinf : SFLean.Full.Operators.InfiniteFormDimensionStatement
      (SFLean.Full.Operators.torusFormDomain j L r) := by
    intro k
    obtain ⟨x, hx, hsep⟩ :=
      SFLean.Full.Operators.Fix.Reuse.OPW011.exists_separate_configurations j hj L r hne (k + 1)
    obtain ⟨f, hf⟩ := SFLean.Full.Operators.Fix.Reuse.OPW011.exists_interpolating_tests x hx hsep
    exact SFLean.Full.Operators.Fix.Reuse.OPW011.finite_jet_subspace f
      (SFLean.Full.Operators.Fix.Reuse.OPW011.interpolating_linearIndependent x f hf)
  intro k
  obtain ⟨E, hE, hdim, hsub, _⟩ := hinf k
  let := hE
  let J := (SFLean.Full.W.ARM03.operatorJet j L).toLinearEquiv
  have hinc : (E.map J.toLinearMap : Set (HilbertJet (.torus L) j)) ⊆
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact SFLean.Full.W.ARM03.operator_domain j L r (hsub hu)
  refine ⟨E.map J.toLinearMap, ?_, ?_, hinc, ?_⟩
  · exact (J.submoduleMap E).finiteDimensional
  · rw [J.finrank_map_eq, hdim]
  · intro u hu v hv he
    apply (jetEquiv (.torus L) j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn (.torus L) r j univ true
      (hinc hu) (hinc hv) he

end SFLean.Full.W.DEDUP01

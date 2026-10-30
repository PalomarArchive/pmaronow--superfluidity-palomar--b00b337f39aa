module

public import SFLean.W.THW020.FormDomain
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THW020.Field

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.THW020
open SFLean.Full.Thermal.Energy

theorem resolventRepresentation_of_compactEmbedding
    (hcompact : CompactEmbeddingStatement) : ResolventRepresentationStatement := by
  intro g hg r j W M hW hM _
  obtain ⟨E, hE⟩ := formLinearity g r j univ true
  have hclosed : IsClosed (E : Set (Jet g j)) := by
    rw [hE]
    exact formDomain_closed g r j univ true
  have hball : IsCompact (closure (Prod.fst ''
      {u : Jet g j | u ∈ E ∧ ‖u.1‖ ^ 2 + kinetic u ≤ 1})) := by
    simpa only [← hE, SetLike.mem_coe] using hcompact g hg r j true
  obtain ⟨R, hpositive, hRcompact, hR⟩ := representation_of_submodule E hclosed hball
    (shiftMultiplier g j W M hW hM) (shiftMultiplier_isPositive g j W M hW hM)
  refine ⟨R, hpositive, hRcompact, ?_⟩
  intro f
  obtain ⟨u, hu, hscalar, hweak⟩ := hR f
  refine ⟨u, ?_, hscalar, ?_⟩
  · rw [← hE]
    exact hu
  · intro v hv
    have hvE : v ∈ E := by
      change v ∈ (E : Set (Jet g j))
      rw [hE]
      exact hv
    have hh := hweak v hvE
    rw [shiftMultiplier_inner hW hM u.1 v.1] at hh
    unfold formPair
    convert hh using 1
    push_cast
    ring

end SFLean.Full.W.THW020

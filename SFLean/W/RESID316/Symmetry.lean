module

public import SFLean.W.RESID316.Indices
public import SFLean.W.THX002.Symmetry

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.RESID316
open SFLean.Full.Thermal.Energy

theorem formDomain_region_univ {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {b : Bool} : formDomain g r j O b ⊆ formDomain g r j univ b := by
  apply closure_mono
  rintro u ⟨f, hf, hp, hc, hs, hb, hLp, hd, hu⟩
  refine ⟨f, hf, hp, hc, ?_, hb, hLp, hd, hu⟩
  intro X hX
  obtain ⟨hx, hdist⟩ := hs hX
  exact ⟨fun i => ⟨(hx i).1, mem_univ _⟩, hdist⟩

theorem symmetric_coefficients_on_fibres {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {α : Type*} (v : (Fin j → α) → Scalar g j)
    (hcov : ∀ (π : Equiv.Perm (Fin j)) m,
      SFLean.Full.W.THW018.reindexScalar g j π.symm (v m) = v (m ∘ π))
    (u : Jet g j) (hu : u ∈ formDomain g r j O true)
    (m l : Fin j → α) (hml : tupleOccupation m = tupleOccupation l) :
    inner ℂ (v m) u.1 = inner ℂ (v l) u.1 := by
  obtain ⟨π, hπ⟩ := tupleOccupation_eq_exists_perm m l hml
  have hfix := SFLean.Full.W.THX002.formDomain_scalar_reindex
    (formDomain_region_univ hu) π.symm
  calc
    inner ℂ (v m) u.1 = inner ℂ
        (SFLean.Full.W.THW018.reindexScalar g j π.symm (v m))
        (SFLean.Full.W.THW018.reindexScalar g j π.symm u.1) :=
      ((SFLean.Full.W.THW018.reindexScalar g j π.symm).inner_map_map _ _).symm
    _ = inner ℂ (v l) u.1 := by rw [hcov, hπ, hfix]

end SFLean.Full.W.RESID316

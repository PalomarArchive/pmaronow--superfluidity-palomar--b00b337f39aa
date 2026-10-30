module

public import SFLean.W.HFKA.Geometry
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.HFKA03

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι]

theorem smoothJets_mono {G H : Set (Euclidean ι)} (h : G ⊆ H) :
    euclideanSmoothJets ι G ⊆ euclideanSmoothJets ι H := by
  rintro u ⟨f, hs, hc, hfG, hf, hg, rfl⟩
  exact ⟨f, hs, hc, hfG.trans h, hf, hg, rfl⟩

theorem formDomain_mono {G H : Set (Euclidean ι)} (h : G ⊆ H) :
    euclideanFormDomain ι G ⊆ euclideanFormDomain ι H :=
  closure_mono (smoothJets_mono h)

theorem smoothJets_inner_eventually {G : Set (Euclidean ι)} (hG : IsOpen G)
    {u : Operators.FormJet (EuclideanL2 ι) ι} (hu : u ∈ euclideanSmoothJets ι G) :
    ∀ᶠ n in atTop, u ∈ euclideanSmoothJets ι (innerDomain G n) := by
  obtain ⟨f, hs, hc, hfG, hf, hg, rfl⟩ := hu
  filter_upwards [HFKA.innerDomain_compact_eventually hG hc hfG] with n hn
  exact ⟨f, hs, hc, hn, hf, hg, rfl⟩

theorem smoothJets_eq_iUnion_inner {G : Set (Euclidean ι)} (hG : IsOpen G) :
    euclideanSmoothJets ι G = ⋃ n, euclideanSmoothJets ι (innerDomain G n) := by
  apply Subset.antisymm
  · intro u hu
    obtain ⟨n, hn⟩ := (smoothJets_inner_eventually hG hu).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  · exact iUnion_subset fun n => smoothJets_mono
      (subset_closure.trans (HFKA.innerDomain_closure_subset G n))

theorem formDomain_eq_closure_iUnion_inner {G : Set (Euclidean ι)} (hG : IsOpen G) :
    euclideanFormDomain ι G =
      closure (⋃ n, euclideanFormDomain ι (innerDomain G n)) := by
  apply Subset.antisymm
  · rw [euclideanFormDomain, smoothJets_eq_iUnion_inner hG]
    exact closure_mono (iUnion_mono fun _ => subset_closure)
  · apply closure_minimal
    · exact iUnion_subset fun n => formDomain_mono
        (subset_closure.trans (HFKA.innerDomain_closure_subset G n))
    · exact isClosed_closure

omit [Fintype ι] in
theorem physicalSpace_mono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {D E : Set (Operators.FormJet H ι)} (h : D ⊆ E) :
    Operators.physicalSpace D ≤ Operators.physicalSpace E :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono h))

theorem physicalSpace_inner_mono (G : Set (Euclidean ι)) :
    Monotone (fun n => Operators.physicalSpace
      (euclideanFormDomain ι (innerDomain G n))) := by
  intro n m hnm
  exact physicalSpace_mono (formDomain_mono (HFKA.innerDomain_mono G hnm))

theorem physicalSpace_inner_le (G : Set (Euclidean ι)) (n : ℕ) :
    Operators.physicalSpace (euclideanFormDomain ι (innerDomain G n)) ≤
      Operators.physicalSpace (euclideanFormDomain ι G) :=
  physicalSpace_mono (formDomain_mono
    (subset_closure.trans (HFKA.innerDomain_closure_subset G n)))

theorem physicalSpace_eq_closure_iSup_inner {G : Set (Euclidean ι)} (hG : IsOpen G) :
    Operators.physicalSpace (euclideanFormDomain ι G) =
      (⨆ n, Operators.physicalSpace
        (euclideanFormDomain ι (innerDomain G n))).topologicalClosure := by
  let S := (⨆ n, Operators.physicalSpace
    (euclideanFormDomain ι (innerDomain G n))).topologicalClosure
  have hc : Continuous (Operators.scalar : Operators.FormJet (EuclideanL2 ι) ι →
      EuclideanL2 ι) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => EuclideanL2 ι) none).continuous
  have hD : ∀ u ∈ euclideanFormDomain ι G, Operators.scalar u ∈ S := by
    apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage hc)
    intro u hu
    obtain ⟨n, hn⟩ := (smoothJets_inner_eventually hG hu).exists
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n
      (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨u, subset_closure hn, rfl⟩)))
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hD u hu))
      (Submodule.isClosed_topologicalClosure _)
  · exact Submodule.topologicalClosure_minimal _
      (iSup_le (physicalSpace_inner_le G)) (Submodule.isClosed_topologicalClosure _)

theorem physicalSpace_eq_closure_iUnion_inner {G : Set (Euclidean ι)} (hG : IsOpen G) :
    (Operators.physicalSpace (euclideanFormDomain ι G) : Set (EuclideanL2 ι)) =
      closure (⋃ n, (Operators.physicalSpace
        (euclideanFormDomain ι (innerDomain G n)) : Set (EuclideanL2 ι))) := by
  rw [physicalSpace_eq_closure_iSup_inner hG, Submodule.topologicalClosure_coe,
    Submodule.coe_iSup_of_directed _ (physicalSpace_inner_mono G).directed_le]

end SFLean.Full.W.HFKA03

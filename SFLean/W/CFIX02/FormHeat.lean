module

public import SFLean.W.CFIX02.FieldEvolution

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

def formEmbedding (D : Submodule ℂ (Operators.FormJet H ι)) :
    D →L[ℂ] Operators.physicalSpace (D : Set (Operators.FormJet H ι)) :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).comp D.subtypeL).codRestrict _ (by
    intro u
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨(u : Operators.FormJet H ι), u.property, rfl⟩)

theorem form_family_eigenvector (D : Submodule ℂ (Operators.FormJet H ι))
    (q : Operators.FormJet H ι → ℝ) (b : Operators.FormJet H ι → Operators.FormJet H ι → ℂ)
    (hb : Operators.FormPairLaws (D : Set (Operators.FormJet H ι)) b q)
    (P : ℝ → Operators.physicalSpace (D : Set (Operators.FormJet H ι)) →L[ℂ]
      Operators.physicalSpace (D : Set (Operators.FormJet H ι)))
    (M : ℝ) (hP : Contrib.HFKA05.HeatEvolutionStatement P M)
    (hcrit : ∀ f : Operators.physicalSpace (D : Set (Operators.FormJet H ι)),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖f‖^2 - Real.exp (-M*t) * (inner ℂ f (P t f)).re ≤ C*t) →
      ∃ u ∈ D, Operators.scalar u = (f : H))
    (hderiv : ∀ u ∈ D, ∀ f : Operators.physicalSpace (D : Set (Operators.FormJet H ι)),
      Operators.scalar u = (f : H) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖f‖^2 - (inner ℂ f (P t f)).re))
        (𝓝[>] 0) (𝓝 (q u)))
    (u : D) (a : ℝ)
    (hu : ∀ v ∈ D, b v u = (a : ℂ) * inner ℂ (Operators.scalar v)
      (Operators.scalar (u : Operators.FormJet H ι)))
    (hu1 : ‖Operators.scalar (u : Operators.FormJet H ι)‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    P t (formEmbedding D u) = (Real.exp (-t*a) : ℂ) • formEmbedding D u := by
  let B := OPW062.pairOn D q b hb
  let s := (formEmbedding D).toLinearMap
  apply field_form_eigenvector s B (fun u : D => q u)
    (fun u v => hb.2.1 u u.property v v.property)
    (fun u => hb.1 u u.property) P M hP
  · intro f hf
    obtain ⟨v, hv, hvf⟩ := hcrit f hf
    exact ⟨⟨v, hv⟩, Subtype.ext hvf⟩
  · intro v
    exact hderiv v v.property (s v) rfl
  · intro v
    exact hu v v.property
  · exact hu1
  · exact ht

end SFLean.Full.W.CFIX02
